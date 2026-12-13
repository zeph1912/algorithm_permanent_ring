"""Check provenance, rebuild the adapted proof, and inspect the compiler's axiom reports."""
import os
import re
import sys
import subprocess
from pathlib import Path

os.chdir(Path(__file__).resolve().parent)
subprocess.run([sys.executable, "base/anc/verify_checksums.py"], check=True)
p = Path("lean")
files = [*p.glob("*.lean"), *p.glob("*/*.lean")]
if len(files) != 69:
    raise SystemExit("unexpected local source count")
for f in files:
    if re.search(r"\b(?:sorry|admit|sorryAx|axiom|native_decide)\b", f.read_text()):
        raise SystemExit("inspect " + str(f))
print("Scanned", len(files), "local Lean sources", flush=True)
subprocess.run(["lean","--version"], cwd=p, check=True)
cmd = [sys.executable, "build.py", "--full", "Audit"]
process = subprocess.run(cmd, text=True, cwd=p, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(process.stdout, end="", flush=True)
process.check_returncode()
if "Compiled or current 69 of 69 failed []" not in process.stdout:
    raise SystemExit("incomplete build")
reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",process.stdout)
permitted = {"propext","Classical.choice","Quot.sound"}
names = set()
for name, axioms in reports:
    if set(axioms.split(", ")) - permitted:
        raise SystemExit("unexpected axiom dependency for " + name)
    names.add(name)
for name in re.findall(r"^#print axioms (\S+)", (p/"Audit.lean").read_text(), re.M):
    if not (name in names or "Permanent."+name in names):
        raise SystemExit("missing dependency report for " + name)
print("Axiom audit passed for", len(names), "distinct declarations.")
