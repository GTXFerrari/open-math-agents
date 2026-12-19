#!/usr/bin/bash
set -euo pipefail
mkdir -p out logs
: "${JOBS:=12}"
export LEAN_PATH="$PWD/out:${LEAN_PATH:-}"
# A task is complete only if Lean returned success and created its module.
seq 0 399 | xargs -n1 -P "$JOBS" bash -c '
  set -euo pipefail
  printf -v mod "Part%03d" "$1"
  if test -s "out/$mod.olean" && test -s "logs/$mod.ok" &&
     sha256sum --check --status "logs/$mod.ok"; then exit 0; fi
  if nice -n 9 lean -j1 -o "out/$mod.olean" "$mod.lean" > "logs/$mod.log" 2>&1 &&
    test -s "out/$mod.olean"; then
    sha256sum "$mod.lean" Raw.lean out/Raw.olean "out/$mod.olean" > "logs/$mod.ok"
  else
    echo "Failed $mod"
    head -c 260 "logs/$mod.log"
    exit 1
  fi
' verify
printf 'Verified %s parts\n' "$(find logs -maxdepth 1 -name 'Part*.ok' | wc -l)"
date -u
