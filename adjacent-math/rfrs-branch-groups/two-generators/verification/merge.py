"""Reproduce the two single-module checks from the pinned Lean sources."""
import re
from pathlib import Path
folder = Path(__file__).resolve().parent
src = folder.parent / "lean"
seen = set()
def visit(name):
    if name in seen or name == "Mathlib":
        return
    seen.add(name)
    file = name.replace(".", "/") + ".lean"
    s = (src / file).read_text()
    for dep in re.findall(r"^import (\S+)", s, re.M):
        visit(dep)
    chunks.append("-- fg/" + file + "\n" + re.sub(r"^import .*", "", s, flags=re.M) + "\n")

chunks = ["import Mathlib\n\n"]
for name in ["BIWB7", "FGBIWB"]:
    visit(name)
assert len(seen) == 26
(folder / "Original.lean").write_text("".join(chunks))
proof = (src / "TwoGen.lean").read_text()
assert proof.count("import FGBIWB.Main") == 1
(folder / "Sharp.lean").write_text(proof.replace("import FGBIWB.Main", "import Original"))
