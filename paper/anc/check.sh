#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
mkdir -p replay
for t in matroid_section_check order_one depth8 pit_validate reductions field_check cube_lift
do
  python3 "$t.py" > "replay/$t.txt"
  diff -u "$t.txt" "replay/$t.txt"
  echo "$t passed"
done
