"""Inventory of proof locations across a complete set of local origin refs.

Run from any working directory in an ordinary Git clone. No network requests,
checkouts or branch writes. The inputs are the manifest in the main snapshot,
the hand-checked tables next to this script, and git objects at pinned SHAs.
"""
from pathlib import Path
from collections import defaultdict
import argparse
import csv
import hashlib
import io
import json
import re
import subprocess
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SITE = "https://github.com/Infinilux/xiaoti-kuangzuo"
DEV = "formalize/preprint-theorem"
AUD = "research-audits/"
CORE = AUD + "lean-preprint-cores/Cores/"
MANIFEST = AUD + "TopicBranchManifest.json"


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def text(*args):
    return git(*args).decode("utf-8-sig")


def rows(file):
    with (HERE / file).open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def write_tsv(out, name, fields, records):
    with (out / (name + ".tsv")).open("w", encoding="utf-8-sig", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(fields)
        w.writerows(records)


def unit(p):
    return "/".join(p.split("/")[:2])


def tree(ref):
    items = {}
    for s in git("ls-tree", "-rz", "--full-tree", ref).split(b"\x00"):
        if s:
            h, raw = s.split(b"\t", 1)
            items[raw.decode("utf8")] = h.split()[-1].decode("ascii")
    return items


def grouped(files):
    d = defaultdict(set)
    for p in files:
        if "/" in p:
            d[unit(p)].add(p)
    return d


def blobs(hashes):
    """Read the requested Git blobs in one process, without a checkout."""
    if not hashes:
        return {}
    raw = subprocess.check_output(
        ["git", "-C", str(ROOT), "cat-file", "--batch"],
        input=("\n".join(sorted(hashes)) + "\n").encode("ascii"))
    stream = io.BytesIO(raw)
    result = {}
    for h in sorted(hashes):
        obj, kind, size = stream.readline().split()
        assert obj.decode() == h and kind == b"blob"
        result[h] = stream.read(int(size))
        assert stream.read(1) == b"\n"
    assert stream.read() == b""
    return result


def remote_refs():
    names = text("for-each-ref", "refs/remotes/origin",
                 "--format=%(objectname) %(refname:strip=3)").splitlines()
    return {n: h for h, n in (line.split() for line in names) if n != "HEAD"}


def on_main(f):
    return f.startswith(("problems/", "adjacent-math/")) or (
        f.startswith(AUD) and f.endswith(".md") and f.count("/") == 1)


def lean(paths):
    return {p for p in paths if p.endswith(".lean")}


def title(markdown):
    # Some project roots hold several papers, so this is a *sample title*.
    match = re.search(r"(?m)^#\s+(.+)$", markdown)
    return re.sub(r"\[([^]]+)\]\([^)]+\)", r"\1", match[1]).strip() if match else ""


def scan(refs, manifest=None):
    assert "main" in refs and DEV in refs
    assert all(re.fullmatch(r"[a-f0-9]{40}", h) for h in refs.values())
    trees = {n: tree(h) for n, h in refs.items()}
    main = trees["main"]
    dev = trees[DEV]
    allunits = {unit(p) for p in main if on_main(p)}
    subjects = {r["path"]: r["subject"] for r in rows("subjects.tsv")}
    main_groups = grouped(main)
    dev_groups = grouped(dev)
    if manifest is None:
        manifest = json.loads(text("show", refs["main"] + ":" + MANIFEST))
    topic = {b["branch"]: b for b in manifest["branches"]}
    assert set(topic) <= set(trees)
    registry = defaultdict(list)
    for name, b in topic.items():
        for entry in b["entries"]:
            registry[entry].append(name)
    labels = {n.removeprefix("topics/"): b["title"] for n, b in topic.items()}
    assert set(subjects.values()) <= set(labels) | {"ledger"}
    assert len(subjects) == len(rows("subjects.tsv")), "duplicate subject path"
    # The two inventories are distinguished even when the topic is empty.
    lists = {}
    delta = []
    for name, files in trees.items():
        scope = {p for p in main if unit(p) in topic[name]["entries"]} if name in topic else set(main)
        actual = {p for p in files if "/" in p} if name in topic else set(files)
        missing = scope - actual
        extra = actual - scope
        changed = {p for p in actual & scope if files[p] != main[p]}
        for kind, ps in [("missing", missing), ("changed", changed), ("extra", extra)]:
            delta.extend((name, kind, p, main.get(p, ""), files.get(p, "")) for p in sorted(ps))
        t = dict(sha=refs[name], tracked=len(files), lean=len(lean(files)),
                 entries=0, base=len(scope), baseLean=len(lean(scope)),
                 missing=len(missing), missingLean=len(lean(missing)),
                 extra=len(extra), extraLean=len(lean(extra)), changed=len(changed),
                 changedLean=len(lean(changed)))
        if name in topic:
            readme = text("show", refs[name] + ":README.md")
            units = set(topic[name]["entries"])
            actual_units = {unit(p) for p in actual}
            m = re.search(r"收录\s*\*{0,2}(\d+)\*{0,2}\s*个主题", readme)
            t.update(entries=len(units), recorded=int(m[1]) if m else None,
                     absent=sorted(units - actual_units), surplus=sorted(actual_units - units),
                     unlisted=sorted(p for p in units if p not in readme),
                     affected=len({unit(p) for p in missing | changed | extra}),
                     source=topic[name].get("last_synced_main_commit", ""))
        lists[name] = t
    snap = {**dev, **main}
    content = blobs({h for f, h in snap.items() if f.endswith((".md", ".zip", ".lean"))}
                    | {h for f,h in dev.items() if f.startswith(CORE) and f.endswith(".lean")}
                    | {main["ResearchBacklog.zh.md"]})
    def source(p):
        return content[snap[p]].decode("utf-8-sig", "replace")
    art = defaultdict(set)
    # Associate cross-directory packages with a project. A package may serve
    # more than one subquestion. Its presence does not certify the endpoint.
    mapping = {
        "PS1C": "problems/ps1c-supercompact-powerset-definability",
        "Abelian": "problems/abelian-nielsen-schreier-choice",
        "Mitchell": "problems/rank-to-rank-universal-countable-mitchell-posets",
        "BenNeriaHayutOmegaTwo": AUD + "BenNeriaHayutOmegaTwo.md",
        "Henson": AUD + "GuzmanTodorcevicHigherHensonClosure.md",
        "KM7": "problems/choiceless-normal-measure-cardinality",
    }
    def associated(s):
        return next((e for k, e in mapping.items() if s.startswith(k)), None)
    archives = []
    for f in sorted(snap):
        if f.endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(content[snap[f]])) as z:
                for x in z.infolist():
                    if not x.filename.endswith(".lean"):
                        continue
                    root = Path(x.filename).name
                    entry = (unit(f) if f.startswith("problems/") else
                             (mapping["Abelian"] if "/abelian-nielsen-schreier/" in x.filename
                              else associated(root)))
                    sha = hashlib.sha256(z.read(x)).hexdigest()
                    archives.append((f, x.filename, sha, entry or ""))
                    if entry:
                        art[entry].add(f)
        if f.startswith(AUD) and f.endswith(".lean") and f.count("/") == 1:
            entry = associated(Path(f).name)
            if entry:
                art[entry].add(f)
    art["problems/pfa-derived-model"].update(p for p in main if
        p.startswith(AUD + "pfa-derived-model-lean/") and p.endswith(".lean"))
    for f, g in [("Simultaneous0120And0121.md", "lean"),
                 ("SharpPlanarScramble.md", "sharp-planar-scramble")]:
        art["adjacent-math/" + f].update(lean(main_groups["adjacent-math/" + g]))
    detail = defaultdict(list)
    focus = rows("focus.tsv")
    assert len(set(r["key"] for r in focus)) == len(focus)
    local_declarations = {
        "UD": ("TwoCardinals", ("q312",)),
        "EH": ("OrdinalColouring", ("remark38", "both_colours")),
        "SC": ("StableCore", ("question2",)),
        "KY": ("KYGroundModel.Q42Composition", ("karagila_yuan_Q42_relative_consistency",)),
        "HY": ("HODGrounds", ("q18", "q19")),
        "BT3": ("BT", ("q3",)),
        "CJT": ("CJT", ("q81ii",)),
        "FH1": ("LocalCompactness", ("q29_first",)),
        "FH4": ("LocalCompactness", ("q29_fourth",)),
        "G": ("Cube", ("not_cic_succ", "successor_cubes")),
    }
    for r in focus:
        p, a = r["entry"], r["anchor"]
        assert p in allunits, p
        if a.startswith("C:"):
            file, th = a[2:].split(".", 1)
            path = CORE + file + ".lean"
            assert re.search(r"\btheorem\s+" + re.escape(th) + r"\b", content[dev.get(path, main.get(path))].decode("utf-8-sig")), a
            spaces = {"Decoration":"Cano.Stationary", "ModalBounds":"Modal", "Grouping":"Ultrahuge",
                      "Tukey":"RandomPart", "Crisis":"WSC", "ReducedPower":"RandomPart.Coin"}
            r["theorem"] = spaces.get(file, file) + "." + th
            r["target"] = path
        elif a.startswith("R:"):
            r["target"] = AUD + a[2:]
        else:
            r["target"] = p + "/" + a
        assert r["target"] in snap, r
        r["dev"] = main.get(r["target"]) != dev.get(r["target"]) and r["target"] in dev
        if r["key"] in local_declarations:
            ns, declarations = local_declarations[r["key"]]
            src = source(r["target"])
            assert "namespace " + ns in src
            assert all(re.search(r"\btheorem\s+" + re.escape(decl) + r"\b", src)
                       for decl in declarations), r
            r["theorem"] = " / ".join(ns + "." + decl for decl in declarations)
        if "theorem" in r:
            first = r["theorem"].split(" / ")[0].rsplit(".", 1)[-1]
            body = source(r["target"])
            mark = re.search(r"(?m)^\s*(?:@[^{\n]+?\s+)?theorem\s+" + re.escape(first) + r"\b", body)
            if not mark:
                mark = re.search(r"\btheorem\s+" + re.escape(first) + r"\b", body)
            assert mark, (r["key"], first)
            r["line"] = body.count("\n", 0, mark.start()+mark[0].index("theorem")) + 1
        if unit(r["target"]) != p and r["target"].endswith(".lean"):
            art[p].add(r["target"])
        detail[p].append(r)
    scores = defaultdict(list)
    for i, line in enumerate(content[main["ResearchBacklog.zh.md"]].decode("utf8").splitlines(), 1):
        parts = line.split("|")
        if len(parts) < 6 or not re.fullmatch(r"[1-5](\.\d+)?", parts[3].strip()):
            continue
        links = re.findall(r"\]\(((?:problems|adjacent-math|research-audits)/[^)]+)\)", line)
        for p in {unit(f) for f in links}:
            if p in allunits:
                scores[p].append([i, parts[3].strip()])
    cross = {r["path"]:r for r in rows("crosswalk.tsv")}
    assert set(cross) <= allunits
    assert len(cross) == len(rows("crosswalk.tsv")), "duplicate cross-listing"
    inventory = []
    for p in sorted(allunits):
        if subjects.get(p) == "ledger":
            continue
        names = registry.get(p, [])
        files = main_groups[p]
        sources = sorted(f for f in files if f.endswith(".md"))
        def md_order(f):
            score = 0 if f.endswith("/PaperProof.md") else (1 if "/paper/" in f else 2)
            return score, f.count("/"), len(f), f
        sample = min(sources, key=md_order) if sources else min(lean(files), default=None)
        by_topic = {}
        for n in names:
            t = trees[n]
            absent = files - t.keys()
            stale = {f for f in files & t.keys() if main[f] != t[f]}
            by_topic[n] = [len(files)-len(absent), len(lean(files-absent)),
                           len(absent), len(lean(absent)), len(stale)]
        tag = names[0].removeprefix("topics/") if names else subjects.get(p, "review")
        row = cross.get(p, {})
        primary = row.get("primary", tag)
        also = [x for x in row.get("also", "").split(",") if x]
        assert (set(also) | {primary}) <= set(labels) | {"review"}
        assert primary not in also
        if tag not in (primary, "review"):
            assert tag in also
        local = lean(files)
        own = lean(dev_groups[p]) - local
        other = sorted(art[p] - local)
        inventory.append(dict(path=p, title=(title(source(sample)) or Path(sample).stem) if sample else "", sample=sample,
                         subject=primary, also=also, reason=row.get("reason",""), changedSubject=tag!=primary,
                         topics=by_topic, files=len(files), md=len(sources),
                         lean=len(local), extraLean=len(own), external=other,
                         localFiles=sorted(local), devFiles=sorted(own),
                         focus=detail[p], ranks=scores[p]))
    return dict(branches=lists, labels=labels, units=inventory, archives=archives,
                differences=delta, duplicateEntries={u: v for u, v in registry.items() if len(v)>1},
                unassigned=sorted(p for p in allunits - registry.keys() if subjects.get(p) != "ledger"),
                ledger=sorted(u for u, g in subjects.items() if g=="ledger"),
                unlistedLean=sorted(p for p in lean(main) if unit(p) not in registry))


def emit(d, out):
    out.mkdir(exist_ok=True, parents=True)
    write_tsv(out, "changes", ["branch", "state", "path", "main_blob", "branch_blob"],
              d["differences"])
    write_tsv(out, "archives", ["file", "member", "sha256", "associated_entry"], d["archives"])
    write_tsv(out, "entries",
              ["path", "sample_title", "sample_document", "primary_subject", "other_subjects", "rationale",
               "mirror", "main_files", "main_lean", "lean_missing_from_mirror",
               "additional_lean_on_development_branch", "separate_material", "backlog_rows"],
              ([u["path"], u["title"], u["sample"], u["subject"], ", ".join(u["also"]), u["reason"], ", ".join(u["topics"]),
                u["files"], u["lean"], sum(r[3] for r in u["topics"].values()) if u["topics"] else "",
                u["extraLean"], ", ".join(u["external"]),
                ", ".join(f"L{i} ({s})" for i, s in u["ranks"])] for u in d["units"]))
    path = out / "report.json"
    path.write_text(json.dumps(d, ensure_ascii=False, indent=1) + "\n", encoding="utf8")
    if (HERE / "catalog.html").is_file():
        slim = {k:v for k, v in d.items() if k not in ("differences", "archives")}
        slim["archiveCount"] = len(d["archives"])
        page = (HERE / "catalog.html").read_text(encoding="utf-8-sig")
        data = json.dumps(slim, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
        (out / "index.html").write_text(page.replace("@@SNAPSHOT@@", data), encoding="utf8")
    topic = {n:t for n,t in d["branches"].items() if n.startswith("topics/")}
    print(len(d["branches"]), "branches,", len(d["units"]), "entries,",
          len(d["archives"]), "archived Lean members,",
          len({a[2] for a in d["archives"]}), "distinct member contents.")
    print("Under mirrored roots:",
          sum(t["missingLean"] for t in topic.values()), "missing Lean files,",
          sum(t["changedLean"] for t in topic.values()), "modified Lean files.")
    print("Unassigned:", d["unassigned"], "Duplicate manifest entries:", d["duplicateEntries"])


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("out", type=Path, help="Write the report and TSV files here")
    ap.add_argument("--current", action="store_true",
                    help="Read local origin/* refs instead of the frozen snapshot")
    args = ap.parse_args()
    ids = remote_refs() if args.current else json.loads((HERE / "snapshot.json").read_text(encoding="utf8"))
    emit(scan(ids), args.out)
