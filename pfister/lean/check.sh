#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ ${1:-} != --inside ]]; then exec ./env.sh bash check.sh --inside; fi
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|implemented_by)([^[:alnum:]_]|$)' Ring/*.lean Audit.lean; then exit 1; fi
rm -f .build/Ring/*.olean
python3 build.py
for src in Ring/*.lean; do
  test -s ".build/${src%.lean}.olean" || { echo "Skipped $src"; exit 1; }
done
lean -DwarningAsError=true Audit.lean | tee .build/audit.log
python3 verify_audit.py .build/audit.log
echo "Checked Dust.StationaryDustTorus and audited standard dependencies."
