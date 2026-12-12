#!/usr/bin/env python3
"""Build in an empty directory using a prepared Mathlib environment."""
import argparse
import concurrent.futures as futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
SRC = HERE / "Lean"
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
FLAGS = ["-j2", "--tstack=131072", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]


def imports(mod):
    return re.findall(r"^import\s+(\S+)", (SRC / (mod + ".lean")).read_text(), re.M)


def graph():
    deps = {}
    def add(mod):
        if mod in deps:
            return
        local = [x for x in imports(mod) if not x.startswith("Mathlib.")]
        for x in local:
            add(x)
        deps[mod] = set(local)
    add("Audit")
    return deps


def run(project, mode, jobs, out):
    def lake(*args):
        return sp.check_output(["lake", "env", *args], cwd=project, text=True).strip()
    version = lake("lean", "--version")
    print(version, flush=True)
    if LEAN not in version:
        raise SystemExit("Lean build mismatch")
    manifest = json.loads((project / "lake-manifest.json").read_text())
    if not any(pkg["name"] == "mathlib" and pkg.get("rev") == MATHLIB
               for pkg in manifest["packages"]):
        raise SystemExit("Mathlib pin missing from manifest")
    print("Mathlib manifest", MATHLIB)
    checkout = project / manifest["packagesDir"] / "mathlib"
    if (checkout / ".git").exists():
        rev = sp.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
        if rev != MATHLIB:
            raise SystemExit("Mathlib checkout mismatch")
        print("Mathlib checkout", rev)
    env = os.environ.copy()
    env["PATH"] = lake("printenv", "PATH")
    env["LEAN_PATH"] = str(out) + os.pathsep + lake("printenv", "LEAN_PATH")
    env["LEAN_NUM_THREADS"] = "2"
    def execute(args, **kw):
        return sp.run(args, cwd=out, env=env, check=True, **kw)
    def compile_one(mod):
        src = HERE if mod == "DJRStandalone" else SRC
        name = mod + ".lean"
        shutil.copyfile(src / name, out / name)
        digest = hashlib.sha256((out / name).read_bytes()).hexdigest()
        print("SHA256 " + digest + " " + name, flush=True)
        execute(["lean", *FLAGS, "-o", mod + ".olean", name])
    print("Flags", *FLAGS, flush=True)
    if mode == "standalone":
        compile_one("DJRStandalone")
        print("PASS standalone")
        return
    deps = graph()
    print("Lean modules", len(deps))
    done, running = set(), {}
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(done) < len(deps):
            for name, needs in deps.items():
                if name not in done and name not in running.values() and needs <= done:
                    running[pool.submit(compile_one, name)] = name
            if not running:
                raise SystemExit("Cyclic dependency")
            for f in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
                f.result()
                done.add(running.pop(f))
    print("PASS strict compilation of", len(done), "modules", flush=True)
    if mode == "lean":
        return
    names = re.findall(r"^#print axioms (DJR\.\w+)", (SRC / "Audit.lean").read_text(), re.M)
    if len(set(names)) != 10:
        raise SystemExit("Expected ten entry points")
    print("Exporting roots and their transitive dependencies", *names, flush=True)
    export = out / "proofs.jsonl"
    with export.open("wb") as stream:
        execute(["leanexport", "Audit", "--", *names], stdout=stream)
    if not export.stat().st_size:
        raise SystemExit("Empty export")
    print("Export size in bytes", export.stat().st_size, flush=True)
    print("Replaying with leanchecker", flush=True)
    execute(["leanchecker", "--from-export", export.name])
    print("PASS leanchecker", flush=True)
    print("Replaying with Nanoda", flush=True)
    with export.open("rb") as stream:
        execute(["nanoda_bin", str(HERE / "Audit.json")], stdin=stream)
    print("PASS Nanoda", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", nargs="?", type=Path, default=HERE)
    parser.add_argument("--mode", choices=["lean", "all", "standalone"], default="lean")
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="djr-") as tmp:
        run(args.project.resolve(), args.mode, args.jobs, Path(tmp).resolve())
