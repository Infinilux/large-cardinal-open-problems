"""Regression checks for the frozen comparison. The current heads can differ."""
import json
from review import HERE, DEV, scan


def check():
    d = scan(json.loads((HERE / "snapshot.json").read_text(encoding="utf8")))
    branches, entries = d["branches"], d["units"]
    assert len(branches) == 11
    assert len(entries) == len({u["path"] for u in entries}) == 612
    assert not d["unassigned"] and not d["duplicateEntries"]
    assert not any(t.get("absent") or t.get("surplus") for t in branches.values())
    mirrors = [t for k,t in branches.items() if k.startswith("topics/")]
    for k, count in dict(entries=475, baseLean=1868, lean=820, missingLean=1048,
                         missing=1203, changed=2, changedLean=0, extra=0, affected=88).items():
        assert sum(t[k] for t in mirrors) == count, k
    assert len(d["unlistedLean"]) == 78
    assert branches["main"]["lean"] == sum(u["lean"] for u in entries) + 52 == 1946
    assert branches[DEV]["lean"] == 1950
    assert len(d["archives"]) == 98 and len({e[2] for e in d["archives"]}) == 96
    assert not any(not e[3] for e in d["archives"])
    assert sum(1 for u in entries if u["topics"] and u["lean"] and
               not any(t[1] for t in u["topics"].values())) == 81
    assert sum(1 for u in entries if u["external"] and not u["lean"]) == 17
    assert sum(u["changedSubject"] for u in entries) == 7
    assert sum(1 for u in entries if not u["topics"]) == 137
    focus = {f["key"]:f for u in entries for f in u["focus"]}
    assert focus["04"]["theorem"] == "DKO.corrected"
    assert focus["08a"]["theorem"] == focus["08b"]["theorem"] == "Modal.gl_grz"
    assert focus["06a"]["entry"] == focus["06b"]["entry"]
    assert focus["06a"]["target"] != focus["06b"]["target"]
    assert focus["BT1"]["entry"] == focus["BT3"]["entry"]
    assert focus["BT1"]["form"] != focus["BT3"]["form"]
    assert focus["G"]["dev"] and not focus["05"]["dev"]
    print("Frozen branch inventory and scope links passed.")


if __name__ == "__main__":
    check()
