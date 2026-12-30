"""Run with lake env python3 -I verify.py [--fresh] in the pinned project."""
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
if sys.argv[1:] not in ([], ["--fresh"]):
    raise SystemExit("Expected zero arguments or --fresh")
if "version 4.33.1" not in subprocess.check_output(["lean", "--version"], text=True):
    raise SystemExit("Expected Lean 4.33.1")
for line in (here / "SHA256SUMS").read_text().splitlines():
    digest, name = line.split("  ", 1)
    source = (here / name).resolve()
    if not source.is_relative_to(here) or hashlib.sha256(source.read_bytes()).hexdigest() != digest:
        raise SystemExit("Invalid file " + name)

def run(*cmd):
    proc = subprocess.run(cmd, cwd=out, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    return proc.stdout

with tempfile.TemporaryDirectory(prefix="ramsey-check-") as work:
    out = Path(work).resolve()
    paths = [str(out)] + [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
    parent = "OMAReductions/R_Erdos1030_erdos_1030_R3"
    files = [parent, parent + "_H2_R1", "RamseyWindow", "RamseyConsequences", "WindowAudit", "Check"]
    names = set()
    for name in files:
        path = name + ".lean"
        (out / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(here / path, out / path)
        print("Checking", path, flush=True)
        report = run("lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                     "-o", name+".olean", path)
        for thm in re.findall(r"^#print axioms ([A-Za-z0-9_.]+)$", (out/path).read_text(), re.M):
            match = re.search(re.escape("'"+thm+"'") + r" depends on axioms: \[([^\]]*)\]", report)
            if match:
                extra = {s.strip() for s in match[1].split(",")} - {"propext", "Classical.choice", "Quot.sound"}
                if extra:
                    raise ValueError((thm,extra))
            elif "'"+thm+"' does not depend on any axioms" not in report:
                raise ValueError("Missing audit " + thm)
            names.add(thm)
    if len(names) != 21 or "OMA.disproof" not in names:
        raise ValueError("Unexpected theorem set")
    print("Verified", len(names), "named declarations", flush=True)
    if "--fresh" in sys.argv:
        run("leanchecker", "--fresh", "--verbose", "Check")
        print("Fresh kernel replay passed")
