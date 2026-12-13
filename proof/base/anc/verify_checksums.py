#!/usr/bin/env python3
"""Verify the release's SHA256SUMS from any current working directory."""
import hashlib
from pathlib import Path

root = Path(__file__).resolve().parent
entries = (root / "SHA256SUMS").read_text().splitlines()
for line in entries:
    expected, relative = line.split("  ", 1)
    path = root / relative
    if path.is_symlink() or not path.resolve().is_relative_to(root):
        raise SystemExit(f"Unsafe manifest entry: {relative}")
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise SystemExit(f"Checksum mismatch: {relative}")
print(f"Verified {len(entries)} files.")
