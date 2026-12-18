#!/usr/bin/env python3
"""Clean Lean 4 verification. From the project root use lake env python3 verify.py."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import tempfile
import sys

root = Path(__file__).resolve().parent
os.chdir(root)
if sys.version_info >= (3, 7):
    sys.stdout.reconfigure(encoding="utf-8")
files = [
    "Basic", "Ramsey", "Order", "Local", "Counting", "Rows", "Shift", "Translate", "Window", "Lower",
    "Dimension", "Bounds", "Schemes", "Table", "Marks", "Packet", "Pure",
    "Teaching", "Proper", "Main"
]
sources = [Path("StableCompression") / (s + ".lean") for s in files]
sources.append(Path("StableCompression.lean"))
audit = Path("Audit.lean")
if set(sources[:-1]) != set(Path("StableCompression").glob("*.lean")):
    raise SystemExit("The module list has changed. Review the build order first.")
sources.append(Path("Paper.lean"))
sources.append(Path("Alignment.lean"))
toolchain = Path("lean-toolchain").read_text().strip()
version = subprocess.check_output(["lean", "--version"], text=True).strip()
print(version)
if ("version " + toolchain.split(":v")[-1] + ",") not in version:
    raise SystemExit("Unexpected Lean version. See lean-toolchain.")
if 'rev = "v4.19.0"' not in Path("lakefile.toml").read_text(encoding="utf-8"):
    raise SystemExit("Check the mathlib pin in lakefile.toml.")
print("Declared mathlib dependency: v4.19.0")
print("Fresh project output directory, lean -t0 -DwarningAsError=true")
print("Checking input files by SHA-256.")
for path in sources + [audit]:
    text = path.read_text(encoding="utf-8")
    hit = re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b", text)
    if hit:
        raise SystemExit(f"Review {path} for {hit.group(0)}")
    print(hashlib.sha256(path.read_bytes()).hexdigest(), path)

with tempfile.TemporaryDirectory(prefix="stable_check_") as out:
    target = Path(out)
    (target / "StableCompression").mkdir()
    # Existing mathlib files stay on the search path. Only local outputs live here.
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([out, env.get("LEAN_PATH", "")])
    for path in sources + [audit]:
        cmd = ["lean", "-t0", "-DwarningAsError=true"]
        if path != audit:
            cmd.extend(["-o", str(target / path.with_suffix(".olean"))])
        cmd.append(str(path))
        p = subprocess.run(cmd, env=env, text=True, encoding="utf-8",
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if p.stdout:
            print(p.stdout, end="")
        if p.returncode:
            raise SystemExit(f"FAILED {path} (exit {p.returncode})")
        print("PASS", path, flush=True)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    expected = re.findall(r"^#print axioms (\S+)$", audit.read_text(), re.M)
    seen = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", p.stdout)
    required = {
        "Paper.grid_at", "Paper.separation_at", "Paper.grid_explicit",
        "Paper.gridCutoff_formula", "Paper.gridCutoff_le_explicitSide",
        "Paper.messages_iff", "Paper.grid", "Paper.separation", "Paper.order_reduction",
        "Stable.Ramsey.finite", "Stable.FiniteOrder.product_ramsey",
        "Stable.FiniteOrder.sync_at", "Stable.FiniteOrder.reduction",
        "Stable.FiniteOrder.local_works", "Stable.FiniteOrder.works_rows",
        "Stable.separation", "Stable.grid_no_scheme", "Alignment.proper_iff",
        "Alignment.rows_alone", "Alignment.separate_at", "Alignment.encoded_overlap",
        "Alignment.data_card", "Alignment.slide_encoding",
    }
    if (len(expected) != 94 or len(set(expected)) != len(expected)
            or not required.issubset(expected)
            or [name for name, _ in seen] != expected):
        raise SystemExit("Unexpected or incomplete axiom audit.")
    for name, deps in seen:
        extra = {a.strip() for a in deps.split(",")} - allowed
        if extra:
            raise SystemExit(f"Extra axioms in {name}: {extra}")
    print(f"PASS all {len(sources)} project modules and {len(seen)} axiom audits.")
