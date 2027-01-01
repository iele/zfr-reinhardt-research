#!/usr/bin/env python3
"""
Deterministic Lean 4.33.1 build, axiom audit, and optional `leanchecker --fresh`
replay for all 39 upstream base modules and all 231 original modules.

Usage:
    python3 lean/verify.py               # Build all modules + audit axioms
    python3 lean/verify.py --replay      # Also replay every original module with leanchecker --fresh
    python3 lean/verify.py --group standalone_cores
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

GROUPS = [
    "upstream_berkeley_base",
    "first_order_zf",
    "extendible_cliff",
    "proto_berkeley_cliff",
    "standalone_cores",
]

IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.MULTILINE)


def find_bin(name: str) -> str:
    env_key = name.upper()
    if os.environ.get(env_key):
        return os.environ[env_key]
    p = shutil.which(name)
    if p:
        return p
    cand = Path("/tmp/lean433/lean-4.33.1-linux/bin") / name
    if cand.exists():
        return str(cand)
    sys.exit(f"ERROR: could not find `{name}` in PATH or /tmp/lean433/lean-4.33.1-linux/bin")


def collect_modules(lean_root: Path):
    modules = {}
    group_of = {}
    for g in GROUPS:
        gdir = lean_root / g
        if not gdir.exists():
            continue
        for p in sorted(gdir.glob("*.lean")):
            mod = p.stem
            if mod in modules:
                sys.exit(f"Duplicate module name: {mod}")
            modules[mod] = p
            group_of[mod] = g
    return modules, group_of


def topo_sort(modules):
    deps = {}
    for mod, path in modules.items():
        txt = path.read_text(encoding="utf-8")
        imps = [m for m in IMPORT_RE.findall(txt) if m in modules]
        deps[mod] = imps

    order = []
    state = {}

    def dfs(u):
        st = state.get(u, 0)
        if st == 2:
            return
        if st == 1:
            sys.exit(f"Cycle detected involving {u}")
        state[u] = 1
        for v in deps[u]:
            dfs(v)
        state[u] = 2
        order.append(u)

    for m in sorted(modules):
        dfs(m)
    return order, deps


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--replay", action="store_true", help="Replay compiled modules with leanchecker --fresh")
    ap.add_argument("--group", choices=["all"] + GROUPS, default="all", help="Subset to verify")
    args = ap.parse_args()

    lean_bin = find_bin("lean")
    checker_bin = find_bin("leanchecker") if args.replay else None
    lean_root = Path(__file__).resolve().parent

    modules, group_of = collect_modules(lean_root)
    order, deps = topo_sort(modules)

    # Filter if --group specified (keep transitive dependencies)
    if args.group != "all":
        wanted = set()
        def add_rec(m):
            if m in wanted:
                return
            wanted.add(m)
            for d in deps[m]:
                add_rec(d)
        for m, g in group_of.items():
            if g == args.group:
                add_rec(m)
        order = [m for m in order if m in wanted]

    print(f"Using lean: {lean_bin}")
    if checker_bin:
        print(f"Using leanchecker: {checker_bin}")
    print(f"Building {len(order)} modules in topological order...")

    with tempfile.TemporaryDirectory(prefix="zfr_lean_verify_") as tmp:
        tmp_path = Path(tmp)
        env = os.environ.copy()
        env["PATH"] = str(Path(lean_bin).parent) + os.pathsep + env.get("PATH", "")
        env["LEAN_PATH"] = str(tmp_path) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")

        for idx, mod in enumerate(order, 1):
            src = modules[mod]
            dst_src = tmp_path / f"{mod}.lean"
            dst_olean = tmp_path / f"{mod}.olean"
            shutil.copy2(src, dst_src)
            cmd = [lean_bin, "-DwarningAsError=true", "-o", str(dst_olean), str(dst_src)]
            res = subprocess.run(cmd, env=env, cwd=str(tmp_path), capture_output=True, text=True)
            if res.returncode != 0:
                print(f"\n[FAIL] ({idx}/{len(order)}) {group_of[mod]}/{mod}.lean")
                print(res.stdout)
                print(res.stderr)
                sys.exit(res.returncode)
            print(f"[OK]   ({idx:2d}/{len(order)}) {group_of[mod]:22s} / {mod}.lean")

        # Compute terminal/root original modules (their transitive closures cover all 227 original modules)
        original_mods = [m for m in order if group_of[m] != "upstream_berkeley_base"]
        imported_by = {m: set() for m in order}
        for m in order:
            for d in deps[m]:
                imported_by[d].add(m)
        roots = [m for m in original_mods if not imported_by[m]]

        print(f"\nAuditing axioms across {len(roots)} root modules (covering all {len(original_mods)} original modules)...")
        orig_set_lean = ", ".join(f"`{m}" for m in original_mods)
        audit_body = f"""
import Lean
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let origMods : List Name := [{orig_set_lean}]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut checked := 0
  let mut bad : List (Name × List Name) := []
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if let some modName := env.header.moduleNames[idx.toNat]? then
        if origMods.contains modName then
          let axs ← collectAxioms n
          let extra := axs.toList.filter (fun a => !allowed.contains a)
          checked := checked + 1
          if !extra.isEmpty then
            bad := (n, extra) :: bad
  if !bad.isEmpty then
    throwError s!"Disallowed axioms used: {{bad.take 10}}"
  IO.println s!"  checked {{checked}} declarations: only propext / Classical.choice / Quot.sound"
"""
        for idx, m in enumerate(roots, 1):
            audit_file = tmp_path / f"_Audit_{m}.lean"
            audit_file.write_text(f"import {m}\n" + audit_body, encoding="utf-8")
            res = subprocess.run([lean_bin, str(audit_file)], env=env, cwd=str(tmp_path), capture_output=True, text=True)
            if res.returncode != 0:
                print(f"[AUDIT FAIL] {m}")
                print(res.stdout)
                print(res.stderr)
                sys.exit(res.returncode)
            print(f"[AUDIT OK]  ({idx:2d}/{len(roots)}) {m} | {res.stdout.strip()}")

        if args.replay:
            print(f"\nReplaying {len(roots)} root modules with `leanchecker --fresh` (covering full DAG)...")
            for idx, m in enumerate(roots, 1):
                res = subprocess.run([checker_bin, "--fresh", m], env=env, cwd=str(tmp_path), capture_output=True, text=True)
                if res.returncode != 0:
                    print(f"[FAIL] leanchecker --fresh {m}")
                    print(res.stdout)
                    print(res.stderr)
                    sys.exit(res.returncode)
                print(f"[REPLAY OK] ({idx:2d}/{len(roots)}) {m}")

    print("\nALL LEAN VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
