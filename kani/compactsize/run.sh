#!/bin/bash
# Runs every check on both builds of zcash_encoding 0.5.1 and writes one log per run.
# A check must pass; a control must fail. Exits 1 unless every run did as expected.
# With an argument, `no_std` or `std`, runs that build alone.
set -u
cd "$(dirname "$0")"
export PATH="$HOME/.cargo/bin:$PATH"
names=$(grep -oE '^    [a-z0-9_]+ +=' src/lib.rs | tr -d ' =')
case "${1:-}" in
  "") builds="no_std std" ;;
  no_std|std) builds="$1" ;;
  *) echo "usage: $0 [no_std|std]" >&2; exit 2 ;;
esac
mkdir -p logs/no_std logs/std
: > logs/summary.txt
for build in $builds; do
  features=""; [ "$build" = std ] && features="--features std"
  for h in $names; do
    log="logs/$build/$h.log"
    cargo kani $features --harness "$h" > "$log" 2>&1
    verdict=$(grep -E '^VERIFICATION:-' "$log" | tail -1 | sed 's/VERIFICATION:- //')
    ran=$(grep -oE '[0-9]+ total' "$log" | tail -1)
    case "$h" in control_*) want=FAILED ;; *) want=SUCCESSFUL ;; esac
    mark=WRONG; [ "$verdict" = "$want" ] && [ "$ran" = "1 total" ] && mark=ok
    checks=$(grep -oE '[0-9]+ of [0-9]+ failed' "$log" | tail -1)
    echo "$build $h: ${verdict:-no verdict} ($checks), expected $want: $mark" | tee -a logs/summary.txt
  done
done
expected=$(( $(echo $builds | wc -w) * $(echo "$names" | wc -l) ))
[ "$(grep -c ': ok$' logs/summary.txt)" -eq "$expected" ]
