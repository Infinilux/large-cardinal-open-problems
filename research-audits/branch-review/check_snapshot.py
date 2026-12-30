"""Check the recorded inventory, question scopes and GitHub navigation."""
import json
import posixpath
import re
from urllib.parse import unquote

from review import HERE, DEV, SITE, blobs, rows, scan, text, tree

INDEX = "research-audits/branch-review"


def links(refs):
    """Resolve published navigation against exact Git paths, including case."""
    trees = {k: tree(h) for k, h in refs.items()}
    names = {k: set(t) for k, t in trees.items()}
    for n in names:
        for p in trees[n]:
            while "/" in p:
                p = p.rsplit("/", 1)[0]
                names[n].add(p)
    source = trees["main"]
    pages = [("main", p) for p in source if p == "README.md" or
             p.startswith(INDEX + "/") and p.endswith(".md")]
    pages.extend((n, "README.md") for n in trees if n.startswith("topics/"))
    cache = blobs({trees[n][p] for n,p in pages} | {h for f,h in source.items() if f.endswith(".lean")})

    def contents(n,p):
        return cache[trees[n][p]].decode("utf-8-sig")

    total = 0
    for name, page in pages:
        for url in re.findall(r"\]\(([^)\n]+)\)", contents(name, page)):
            base, _, fragment = unquote(url).partition("#")
            if base.startswith(SITE + "/tree/topics/"):
                assert base[len(SITE + "/tree/"):] in trees, url
                total += 1
                continue
            if base.startswith((SITE + "/blob/main/", SITE + "/tree/main/")):
                branch, path = "main", base.split("/main/", 1)[1]
            elif base.startswith(SITE + "/commit/"):
                sha = base.split("/")[-1]
                assert len(sha) == 40 and text("cat-file", "-t", sha).strip()=="commit", url
                total += 1
                continue
            elif "://" in base:
                continue
            else:
                branch = name
                path = posixpath.normpath(posixpath.join(posixpath.dirname(page), base)) if base else page
            assert path in names[branch], (name, page, url, path)
            if fragment.startswith("L") and path.endswith(".lean"):
                line = contents(branch, path).splitlines()[int(fragment[1:])-1]
                assert "theorem " in line, (path, fragment, line)
            elif fragment and path.endswith("questions.md"):
                assert f'id="{fragment}"' in contents(branch, path), (path, fragment)
            total += 1
    print(total, "navigation links and commit references checked.")


def check():
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    refs = json.loads((HERE / "snapshot.json").read_text(encoding="utf8"))
    d = scan(refs)
    branches, entries = d["branches"], d["units"]
    assert len(branches) == 11 and refs["main"] == refs[DEV]
    assert len(entries) == len({u["path"] for u in entries}) == 612
    assert not d["unassigned"] and not d["duplicateEntries"] and not d["differences"]
    assert len(d["ledger"]) == 10
    subjects = {r["path"]:r["subject"] for r in rows("subjects.tsv")}
    assert len(subjects) == len(entries) + len(d["ledger"])
    assert all(len(u["topics"]) == 1 and not u["changedSubject"]
               and u["subject"] == subjects[u["path"]] for u in entries)
    assert sum(bool(u["also"]) for u in entries) == 29
    mirrors = [t for k,t in branches.items() if k.startswith("topics/")]
    assert len(mirrors) == 9
    assert all(t["entries"] == t["recorded"] and not t["unlisted"] and
               not t["absent"] and not t["surplus"] for t in mirrors)
    for key, count in dict(entries=612, base=3160, baseLean=1923, lean=1923, missingLean=0,
                           missing=0, changed=0, changedLean=0, extra=0, affected=0).items():
        assert sum(t[key] for t in mirrors) == count, key
    assert len(d["unlistedLean"]) == 58
    assert branches["main"]["lean"] == sum(u["lean"] for u in entries) + 58 == 1981
    assert all(len(u["localFiles"]) == u["lean"] and not u["devFiles"] for u in entries)
    assert len(d["archives"]) == 98 and len({e[2] for e in d["archives"]}) == 96
    assert all(e[3] for e in d["archives"])
    assert sum(1 for u in entries if u["external"] and not u["lean"]) == 17
    focus = {f["key"]: f for u in entries for f in u["focus"]}
    assert len(focus)==39 and not any(f["dev"] for f in focus.values())
    assert focus["04"]["theorem"] == "DKO.corrected"
    assert focus["08a"]["theorem"] == focus["08b"]["theorem"] == "Modal.gl_grz"
    for x,y in [("06a","06b"), ("BT1","BT3"), ("FH1","FH4"), ("SC","SC3"), ("KY","KY-Y")]:
        assert focus[x]["entry"] == focus[y]["entry"] and focus[x]["target"] != focus[y]["target"]
    assert focus["BT1"]["form"] != focus["BT3"]["form"]
    assert focus["06b"]["theorem"] == "SuperHuge.preserve"
    assert focus["10b"]["theorem"] == "RandomPart.Coin.reduced_power"
    assert focus["HY"]["theorem"] == "HODGrounds.q18 / HODGrounds.q19"
    assert focus["CJT"]["theorem"] == "CJT.q81ii"
    assert focus["BT3"]["theorem"] == "BT.q3"
    assert focus["UD"]["theorem"] == "TwoCardinals.q312"
    assert focus["EH"]["theorem"] == "OrdinalColouring.remark38 / OrdinalColouring.both_colours"
    assert focus["SC"]["theorem"] == "StableCore.question2" and "部分" in focus["SC3"]["form"]
    assert "Q42_relative_consistency" in focus["KY"]["theorem"]
    links(refs)
    print("Frozen branch inventory and scope links passed.")


if __name__ == "__main__":
    check()
