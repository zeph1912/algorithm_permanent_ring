"""Compile the local import closure. Lake supplies the pinned external environment."""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

os.chdir(Path(__file__).resolve().parent)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("modules", nargs="*", default=["Audit"])
parser.add_argument("--full", action="store_true", help="compile every local module afresh")
args = parser.parse_args()
env = json.loads(subprocess.check_output(
    ["lake", "env", "python3", "-c", "import os,json;print(json.dumps(dict(os.environ)))"],
    text=True))
env.setdefault("LEAN_NUM_THREADS", "2")
lean = shutil.which("lean", path=env["PATH"])
out = Path(".lake/build/lib/lean")
deps = {}


def source(module):
    return Path(module.replace(".", "/") + ".lean")


def binary(module):
    return out / source(module).with_suffix(".olean")


def register(module):
    if module in deps:
        return
    src = source(module).read_text()
    lines = re.findall(r"^import +([\w. ]+)", src, re.MULTILINE)
    deps[module] = {k for line in lines for k in line.split() if source(k).is_file()}
    for child in deps[module]:
        register(child)


def compile_module(module):
    dest = binary(module)
    dest.parent.mkdir(exist_ok=True, parents=True)
    if not args.full and dest.exists():
        inputs = [source(module)] + [binary(k) for k in deps[module]]
        if dest.stat().st_mtime_ns > max(p.stat().st_mtime_ns for p in inputs):
            return True
    print("Checking", module, flush=True)
    p = subprocess.run([lean, "-o", str(dest), str(source(module))], env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.stdout:
        print(p.stdout, flush=True)
    return p.returncode == 0


for name in args.modules:
    register(name)
done, busy, errors = set(), {}, []
todo = set(deps)
with ThreadPoolExecutor(max_workers=int(os.environ.get("JOBS", 3))) as pool:
    while todo or busy:
        for name in sorted(todo):
            if deps[name] <= done:
                busy[pool.submit(compile_module, name)] = name
                todo.remove(name)
        if not busy:
            break
        for task in wait(busy, return_when=FIRST_COMPLETED)[0]:
            name = busy.pop(task)
            if task.result():
                done.add(name)
            else:
                errors.append(name)
print("Compiled or current", len(done), "of", len(deps), "failed", errors, flush=True)
if todo or errors:
    sys.exit(1)
