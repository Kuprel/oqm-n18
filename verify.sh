#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build N18
audit=$(lake env lean Audit.lean 2>&1) || { printf '%s\n' "$audit" >&2; exit 1; }
printf '%s\n' "$audit"
replay=$(lake env leanchecker -v N18 N18OneBit N18Six 2>&1) || { printf '%s\n' "$replay" >&2; exit 1; }
printf '%s\n' "$replay"
count=0
for source in N18.lean N18/*.lean N18/Extension/*.lean N18OneBit.lean N18Six.lean; do
    module=$(printf '%s' "${source%.lean}" | tr / .)
    if ! printf '%s\n' "$audit" | grep -Fxq "auditing $module" ||
       ! printf '%s\n' "$replay" | grep -Fxq "replaying $module"; then
        echo "Missing audit or replay for $module" >&2
        exit 1
    fi
    count=$((count+1))
done
echo "Axiom audit and kernel replay passed for all $count N18 modules."
python3 -B n18.py
