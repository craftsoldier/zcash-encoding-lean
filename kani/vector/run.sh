#!/bin/bash
# Runs every check on both builds of zcash_encoding 0.5.1 and writes one log per run.
# A check must pass, Kani must report each claim of its check function as holding or as not
# reached on that line's sizes, and it must reach as many of the check's cases as its line says.
# Each claim must hold on at least one line. A control must fail on the claim its line
# names, and on nothing but claims of this file. No two claims read alike, and each is named by
# a control run on the function that makes it. Exits 1 unless every run did as expected.
# With an argument, `no_std` or `std`, runs that build alone.
set -u
cd "$(dirname "$0")"
export PATH="$HOME/.cargo/bin:$PATH"
case "${1:-}" in
  "") builds="no_std std" ;;
  no_std|std) builds="$1" ;;
  *) echo "usage: $0 [no_std|std]" >&2; exit 2 ;;
esac
src=src/lib.rs
names=$(grep -oE '^    [a-z0-9_]+ +=' $src | tr -d ' =')

# Every line of the two tables must have been found: a name the pattern above misses would
# not be run, and nothing below would notice.
lines=$(grep -cE '= \(unwind [0-9]' $src)
[ "$(echo "$names" | wc -l)" -eq "$lines" ] || { echo "the tables have $lines lines, but $(echo "$names" | wc -l | tr -d ' ') names were found" >&2; exit 1; }

# The claims of a check function: the messages of its assertions.
claims_of() {
  awk -v f="fn $1<" 'index($0, f) == 1 { on = 1 } on { print } on && /^}/ { exit }' $src \
    | grep -E 'assert!' | grep -oE '"[^"]*"' | sed -e 's/^"//' -e 's/"$//'
}

# The check function of a table line.
function_of() { echo "$1" | sed -n 's/.*) *\([a-z0-9_]*\)::<.*/\1/p'; }

# Every assertion of the file must be found as a claim of a check function the tables run: one
# whose message is on another line, or in a function no line runs, would be looked up nowhere.
functions=$(grep -E '^    [a-z0-9_]+ += \(unwind [0-9]' $src | while IFS= read -r l; do function_of "$l"; done | sort -u)
[ "$(echo "$functions" | grep -c .)" -gt 0 ] && ! grep -E '^    [a-z0-9_]+ += \(unwind [0-9]' $src | while IFS= read -r l; do [ -n "$(function_of "$l")" ] || echo none; done | grep -q none \
  || { echo "a table line names no check function" >&2; exit 1; }
found=0
for f in $functions; do
  n=$(claims_of "$f" | grep -c .)
  [ "$n" -gt 0 ] || { echo "no claim was found in $f" >&2; exit 1; }
  found=$((found + n))
done
asserts=$(grep -c 'assert!' $src)
[ "$found" -eq "$asserts" ] || { echo "the file has $asserts assertions, but $found claims were found in the check functions" >&2; exit 1; }

# No two claims about the crate share their words, so that a control names one claim of one
# function. Those that begin "the table gives" are about the table's own arguments.
claims=$(for f in $functions; do claims_of "$f"; done | grep -v '^the table gives')
repeated=$(echo "$claims" | sort | uniq -d)
[ -z "$repeated" ] || { echo "more than one claim reads: $repeated" >&2; exit 1; }

# Every claim about the crate must be named by a control, run on the function that makes it.
named=""; stray=""
while IFS= read -r l; do
  f=$(function_of "$l"); c=$(echo "$l" | sed -n 's/.*fails "\([^"]*\)").*/\1/p')
  if [ -n "$c" ] && claims_of "$f" | grep -qxF -- "$c"; then named="$named$c"$'\n'
  else stray="$stray $(echo "$l" | tr -d ' ' | cut -d= -f1)"; fi
done <<< "$(grep -E '^    control_[a-z0-9_]+ +=' $src)"
[ -z "$stray" ] || { echo "these controls name a claim their function does not make:$stray" >&2; exit 1; }
missing=$(echo "$claims" | sort -u | grep -vxF -- "$named")
[ -z "$missing" ] || { echo "no control names: $missing" >&2; exit 1; }

for build in $builds; do rm -rf "logs/$build"; done
mkdir -p logs/no_std logs/std
: > logs/summary.txt
for build in $builds; do
  features=""; [ "$build" = std ] && features="--features std"
  for h in $names; do
    log="logs/$build/$h.log"
    line=$(grep -E "^    $h +=" $src)
    cargo kani $features --harness "$h" --exact -Z unstable-options --harness-timeout 900 \
      > "$log" 2>&1
    verdict=$(grep -E '^VERIFICATION:-' "$log" | tail -1 | sed 's/VERIFICATION:- //')
    ran=$(grep -oE '[0-9]+ total' "$log" | tail -1)
    # What failed, without the quotation marks Kani puts around an assertion's message.
    failed=$(grep -E '^Failed Checks: ' "$log" | sed -e 's/^Failed Checks: //' -e 's/^"//' -e 's/"$//' | sort -u)
    case "$h" in control_*) want=FAILED ;; *) want=SUCCESSFUL ;; esac
    mark=WRONG; [ "$verdict" = "$want" ] && [ "$ran" = "1 total" ] && mark=ok
    why=""
    if [ "$want" = FAILED ]; then
      fails=$(echo "$line" | sed -n 's/.*fails "\([^"]*\)").*/\1/p')
      echo "$failed" | grep -qxF -- "$fails" || { mark=WRONG; why=" (did not fail on: $fails)"; }
      # Every failure must be a claim of this file: not a loop bound, an index, or an overflow.
      while IFS= read -r f; do
        [ -z "$f" ] && continue
        grep -qF -- "\"$f\"" $src || { mark=WRONG; why="$why (also failed on: $f)"; }
      done <<< "$failed"
    else
      # Kani must list each claim of the check function, as holding or as not reached on this
      # line's sizes. The claims that held are kept, for the count after the loop.
      check=$(echo "$line" | sed -n 's/.*) *\([a-z0-9_]*\)::<.*/\1/p')
      while IFS= read -r c; do
        [ -z "$c" ] && continue
        statuses=$(grep -B1 -F -- "Description: \"\"$c\"\"" "$log" | grep -oE 'Status: [A-Z]+' | sort -u | tr '\n' ' ')
        case "$statuses" in
          "Status: SUCCESS ") echo "$check: $c" >> "logs/$build/held.txt" ;;
          "Status: UNREACHABLE ") ;;
          *) mark=WRONG; why="$why (not shown to hold: $c)" ;;
        esac
      done <<< "$(claims_of "$check")"
      # The cases Kani showed the check to reach, against the number its line gives.
      covers=$(echo "$line" | grep -oE 'covers [0-9]+' | grep -oE '[0-9]+')
      reached=$(grep -oE '[0-9]+ of [0-9]+ cover properties satisfied' "$log" | tail -1 | grep -oE '^[0-9]+')
      [ "${covers:-0}" = "${reached:-0}" ] || { mark=WRONG; why="$why (reached ${reached:-0} cases, not ${covers:-0})"; }
    fi
    # Kani prints FAILED when it runs out of time. That is no verdict, for a control either.
    grep -q 'CBMC timed out' "$log" && { verdict="no answer in 900 s"; mark=WRONG; }
    checks=$(grep -oE '[0-9]+ of [0-9]+ failed' "$log" | tail -1)
    echo "$build $h: ${verdict:-no verdict} ($checks), expected $want: $mark$why" | tee -a logs/summary.txt
  done
  # Each claim of each check function must have held on at least one line of the first table:
  # a claim no line reaches was not checked.
  for check in $(grep -E '^    [a-z0-9_]+ +=' $src | grep -v '^    control_' | sed -n 's/.*) *\([a-z0-9_]*\)::<.*/\1/p' | sort -u); do
    while IFS= read -r c; do
      [ -z "$c" ] && continue
      grep -qxF -- "$check: $c" "logs/$build/held.txt" 2>/dev/null \
        || echo "$build $check: no line reaches the claim: $c: WRONG" | tee -a logs/summary.txt
    done <<< "$(claims_of "$check")"
  done
done
expected=$(( $(echo $builds | wc -w) * lines ))
[ "$(grep -c ': ok$' logs/summary.txt)" -eq "$expected" ] && ! grep -q 'WRONG' logs/summary.txt
