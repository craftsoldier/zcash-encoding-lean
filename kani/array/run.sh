#!/bin/bash
# Runs every check on both builds of zcash_encoding 0.5.1 and writes one log per run.
# A check must pass, and Kani must report each claim of its check function as holding. A control
# must fail on the claim its line names, and on nothing but claims of this file. Exits 1 unless
# every run did as expected. With an argument, `no_std` or `std`, runs that build alone.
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
    | grep -oE '"[^"]*"' | sed -e 's/^"//' -e 's/"$//'
}

# Every claim about `Array` must be named by a control. The two that begin "the table gives"
# are about the table's own arguments.
named=$(grep -oE 'fails "[^"]*"' $src | sed -e 's/^fails "//' -e 's/"$//' | sort -u)
missing=$(grep -vE '= \(unwind [0-9]' $src | grep -E 'assert!|panic!|^ +"' | grep -oE '"[^"]*"' \
  | sed -e 's/^"//' -e 's/"$//' | grep -v '^the table gives' | sort -u | grep -vxF -- "$named")
[ -z "$missing" ] || { echo "no control names: $missing" >&2; exit 1; }

# The claim that is checked only where errors carry a tag: where a line's last argument is `true`.
tag='the error carries what the failing call'"'"'s error carried'

for build in $builds; do rm -rf "logs/$build"; done
mkdir -p logs/no_std logs/std
: > logs/summary.txt
for build in $builds; do
  features=""; [ "$build" = std ] && features="--features std"
  for h in $names; do
    log="logs/$build/$h.log"
    line=$(grep -E "^    $h +=" $src)
    # The bound of the loop that compares two runs of bytes, where the line gives one.
    compare=$(echo "$line" | grep -oE 'compare [0-9]+' | grep -oE '[0-9]+')
    cbmc=""; [ -n "$compare" ] && cbmc="--cbmc-args --unwindset memcmp.0:$compare"
    cargo kani $features --harness "$h" --exact -Z unstable-options --harness-timeout 600 \
      $cbmc > "$log" 2>&1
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
      # Kani must list each claim of the check function, and as holding every time it lists it.
      # A claim it does not list was removed before Kani saw it; one it lists as unreachable
      # was not checked.
      check=$(echo "$line" | sed -n 's/.*) *\([a-z_]*\)::<.*/\1/p')
      tagged=no; echo "$line" | grep -qE 'true>;' && tagged=yes
      while IFS= read -r c; do
        [ -z "$c" ] && continue
        [ "$c" = "$tag" ] && [ "$tagged" = no ] && continue
        statuses=$(grep -B1 -F -- "Description: \"\"$c\"\"" "$log" | grep -oE 'Status: [A-Z]+' | sort -u)
        [ "$statuses" = "Status: SUCCESS" ] || { mark=WRONG; why="$why (not shown to hold: $c)"; }
      done <<< "$(claims_of "$check")"
    fi
    # Kani prints FAILED when it runs out of time. That is no verdict, for a control either.
    grep -q 'CBMC timed out' "$log" && { verdict="no answer in 600 s"; mark=WRONG; }
    checks=$(grep -oE '[0-9]+ of [0-9]+ failed' "$log" | tail -1)
    echo "$build $h: ${verdict:-no verdict} ($checks), expected $want: $mark$why" | tee -a logs/summary.txt
  done
done
expected=$(( $(echo $builds | wc -w) * lines ))
[ "$(grep -c ': ok$' logs/summary.txt)" -eq "$expected" ]
