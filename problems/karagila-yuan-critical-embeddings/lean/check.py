#!/usr/bin/env python3
"""Check every repository Lean module in dependency order.

Run from this directory with Lean 4.36.0 on PATH, or use
`lake env python /path/to/this/check.py` from the pinned Mathlib checkout.
The Mathlib environment must have the required import objects available.
"""
from pathlib import Path
import os
import re
import subprocess
import tempfile


source = Path(__file__).resolve().parent
lean = os.environ.get("LEAN", "lean")
modules = {p.stem: p for p in source.glob("*.lean")}
dependencies = {}
for name, path in modules.items():
    imports = re.findall(
        r"^\s*import[ \t]+([A-Za-z_][A-Za-z0-9_.' ]*)$",
        path.read_text(encoding="utf-8"),
        flags=re.M,
    )
    dependencies[name] = {dep for line in imports for dep in line.split() if dep in modules}

with tempfile.TemporaryDirectory(prefix="karagila-yuan-lean-") as directory:
    out = Path(directory)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(
        v for v in (str(out), env.get("LEAN_PATH", "")) if v
    )
    seen = set()
    while len(seen) < len(modules):
        ready = sorted(
            name for name, deps in dependencies.items()
            if name not in seen and deps <= seen
        )
        if not ready:
            raise SystemExit("Cyclic imports among: " + ", ".join(sorted(modules.keys() - seen)))
        for name in ready:
            print(f"Checking {name}", flush=True)
            subprocess.run(
                [
                    lean, "-j1", "--trust=0", "-DwarningAsError=true",
                    f"--root={source}", "-o", str(out / f"{name}.olean"),
                    str(modules[name]),
                ],
                env=env,
                check=True,
            )
            seen.add(name)
    print(f"Strictly checked {len(seen)} files.")
