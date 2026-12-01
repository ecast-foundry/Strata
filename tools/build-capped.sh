#!/usr/bin/env bash
# Run `lake build` with a memory cap, so a runaway build is killed
# instead of freezing the machine.
#
# Usage:
#   tools/build-capped.sh                          # lake build ColumnarGSets columnar_gsets_main
#   tools/build-capped.sh ColumnarGSets.Foo.Bar    # any lake build targets
#   MEM_MAX=10G tools/build-capped.sh              # change the cap (default 8G)
#
# The cap applies to lake and every lean process it starts, together.
# Swap is disabled for the build so it fails fast instead of thrashing.
# Requires systemd (user session); elsewhere it falls back to a plain build.
set -euo pipefail

cd "$(dirname "$0")/.."

MEM_MAX="${MEM_MAX:-8G}"
if [ "$#" -eq 0 ]; then
  set -- ColumnarGSets columnar_gsets_main
fi

if ! command -v systemd-run >/dev/null 2>&1; then
  echo "build-capped: systemd-run not found; building without a memory cap" >&2
  exec lake build "$@"
fi

echo "build-capped: lake build $* (MemoryMax=$MEM_MAX, no swap)" >&2
set +e
systemd-run --user --scope --quiet \
  -p MemoryMax="$MEM_MAX" -p MemorySwapMax=0 \
  lake build "$@"
status=$?
set -e

if [ "$status" -eq 137 ] || [ "$status" -eq 9 ]; then
  echo "build-capped: killed for exceeding $MEM_MAX (exit $status)." >&2
  echo "build-capped: the last 'Building ...' line above is the module that ran out." >&2
fi
exit "$status"
