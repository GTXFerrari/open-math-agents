#!/usr/bin/env bash
# Run with lake env bash /path/to/verify.sh in the pinned formal-conjectures checkout.
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd -P)"
: "${JOBS:=4}"
: "${PYTHON:=python3}"
[[ "$JOBS" =~ ^[1-9][0-9]*$ ]]
export JOBS
case "$PYTHON" in
  /*) ;;
  *) PYTHON="$(command -v "$PYTHON")" ;;
esac
case "$(lean --version)" in
  *"version 4.33.1"*) ;;
  *) printf 'This certificate was checked with Lean 4.33.1.\n' >&2; exit 1 ;;
esac
# Lake can give paths relative to the calling project.
paths="$("$PYTHON" -I -c 'import os
print(os.pathsep.join(os.path.abspath(d) for d in os.environ["LEAN_PATH"].split(os.pathsep) if d))')"
work="$(mktemp -d "$root/build.XXXXXXXX")"
printf 'Using a fresh directory at %s\n' "$work"
cp "$root"/{Raw,Target,Logic,State,Start,Conclusion,Disproof}.lean "$work"
cp "$root"/{endpoints.tsv,generate_parts.py,assemble.py,check_parts.sh} "$work"
cd "$work"
mkdir out logs
export LEAN_PATH="$work/out:$paths"
"$PYTHON" -I generate_parts.py
"$PYTHON" -I assemble.py
compile() {
  printf 'Checking %s\n' "$1"
  lean -j1 -o "out/$1.olean" "$1.lean" 2>&1 | tee "logs/$1.log"
}
for f in Raw Target Logic State Start Conclusion; do compile "$f"; done
bash check_parts.sh
test "$(find logs -maxdepth 1 -name 'Part*.ok' | wc -l)" -eq 400
compile Join
compile Disproof
if grep -Eq 'sorryAx|sorry|ofReduceBool|ofReduceNat|native_decide|axiom(s)?[[:space:]]*\[.*(_aux|Lean\.trust)' logs/Disproof.log; then
  echo "Unexpected axiom. Inspect logs/Disproof.log." >&2
  exit 1
fi
grep -F 'OMA.disproof' logs/Disproof.log >/dev/null
grep -F 'sun_primorial_conjecture_false' logs/Disproof.log >/dev/null
printf 'Finished. Inspect the axiom lists above. The checked build is in %s\n' "$work"
