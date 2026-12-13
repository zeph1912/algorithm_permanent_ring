"""Verify the release manifest and correspondence of the recorded local proof logs."""
from pathlib import Path
from hashlib import sha256

root = Path(__file__).resolve().parent
lines = (root/"SHA256SUMS").read_text().splitlines()
for line in lines:
    digest, name = line.split("  ", 1)
    f = root/name
    if f.is_symlink() or not f.resolve().is_relative_to(root):
        raise SystemExit(f"Invalid path {name}")
    if sha256(f.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Digest mismatch in {name}")

proof = root/"proof"
src = proof/"lean"
modules = {".".join(f.relative_to(src).with_suffix("").parts)
           for f in [*src.glob("*.lean"), *src.glob("*/*.lean")]}
for log, marker in (("replay.log", "replaying "), ("verification.log", "Checking ")):
    recorded = {s[len(marker):] for s in (proof/log).read_text().splitlines()
                if s.startswith(marker)}
    if len(modules) != 69 or recorded != modules:
        raise SystemExit(f"Module list differs from {log}")
print(f"Verified {len(lines)} release entries. The two recorded logs list all {len(modules)} modules.")
