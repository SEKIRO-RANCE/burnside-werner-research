#!/usr/bin/env bash
set -euo pipefail
case "${1:-}" in
  main-a|supplement|closure|helpers) suite="$1" ;;
  *) printf '%s\n' 'Usage: bash scripts/replay_comparator.sh {main-a|supplement|closure|helpers}' >&2
     exit 2 ;;
esac
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../lean"
exports="$PWD/.lake/comparator/$suite"
for file in comparator.json challenge.ndjson solution.ndjson; do
  if [[ ! -s "$exports/$file" ]]; then
    printf 'Missing %s for %s. Run scripts/export_comparator.py first.\n' "$file" "$suite" >&2
    exit 2
  fi
done
lake_bin="$(lean --print-prefix)/bin/lake"
/usr/bin/time -f 'LINUX_COMPARATOR_PEAK_RSS_KIB=%M LINUX_COMPARATOR_SECONDS=%e' \
  prlimit --as=15032385536 -- \
  bwrap --ro-bind / / --tmpfs /tmp --ro-bind "$exports" /tmp/comparator-input \
  --proc /proc --dev /dev --unshare-net --chdir /tmp -- \
  "$lake_bin" comparator --config /tmp/comparator-input/comparator.json \
  --challenge-from-export /tmp/comparator-input/challenge.ndjson \
  --solution-from-export /tmp/comparator-input/solution.ndjson
printf 'COMPARATOR_PASS suite=%s exit=0\n' "$suite"
