#!/usr/bin/env python3
"""Check changed Lean sources, then import and audit the complete project.

Use --full to compile every project source even when its checked artifact
and all direct project dependencies are up to date. Both Permanent and the bundled Monomial dependency are compiled from source.
Mathlib dependencies may use the standard downloaded cache.
"""
from pathlib import Path
import re
import json
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parent
full = "--full" in sys.argv[1:]
unknown = set(sys.argv[1:]) - {"--full"}
if unknown:
    raise SystemExit(f"Unknown options: {sorted(unknown)}")
build = root / ".lake/build/lib/lean"
checked = set()
visiting = set()


# Resolve Lake's pinned toolchain and dependency search path once. Do not
# keep a separate Lake process resident alongside every Lean invocation.
lean_env = json.loads(subprocess.check_output(
    ["lake", "env", "python3", "-c", "import os,json; print(json.dumps(dict(os.environ)))"],
    cwd=root, text=True,
))
lean = shutil.which("lean", path=lean_env["PATH"])
if lean is None:
    raise SystemExit("Lean executable not found in Lake environment")


def imports(source):
    result = []
    for line in source.read_text().splitlines():
        match = re.match(r"^import\s+([\w. ]+)", line)
        if match:
            result.extend(match.group(1).split())
    return result


def check(module):
    if module in checked:
        return
    if module in visiting:
        raise SystemExit(f"Import cycle at {module}")
    visiting.add(module)
    relative = Path(*module.split("."))
    source = (root / relative).with_suffix(".lean")
    artifact = (build / relative).with_suffix(".olean")
    dependencies = [name for name in imports(source) if name.startswith(("Permanent.", "Monomial."))]
    for dependency in dependencies:
        check(dependency)
    dirty = full or not artifact.exists()
    if not dirty:
        timestamp = artifact.stat().st_mtime_ns
        dirty = source.stat().st_mtime_ns > timestamp or any(
            (build / Path(*dependency.split("."))).with_suffix(".olean").stat().st_mtime_ns > timestamp
            for dependency in dependencies
        )
    if dirty:
        artifact.parent.mkdir(parents=True, exist_ok=True)
        print(f"Checking {module}", flush=True)
        subprocess.run(
            [lean, "-o", str(artifact), str(source)],
            cwd=root, check=True, env=lean_env,
        )
    visiting.remove(module)
    checked.add(module)


check("Permanent")
subprocess.run([lean, "Audit.lean"], cwd=root, check=True, env=lean_env)
