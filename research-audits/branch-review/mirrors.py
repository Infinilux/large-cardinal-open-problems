"""Render subject indexes and optionally prepare fast-forward topic commits.

Reads the pinned full tree and origin/* without checking anything out.
The default is a dry run. No mode updates a ref or pushes to a remote.
"""
from collections import defaultdict
import argparse
import json
from pathlib import Path
import posixpath
import subprocess
from urllib.parse import quote

from review import (DEV, HERE, MANIFEST, ROOT, SITE, git, on_main, remote_refs,
                    rows, scan, text, tree, unit)

INDEX = "research-audits/branch-review"
SECTIONS = {"problems": "原论文问题", "adjacent-math": "相关研究",
            "research-audits": "独立研究稿"}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def manifest_for(source):
    data = json.loads((ROOT / MANIFEST).read_text(encoding="utf-8-sig"))
    data["source_main_commit"] = source
    subjects = {x["path"]: x["subject"] for x in rows("subjects.tsv")}
    require(len(subjects) == len(rows("subjects.tsv")), "duplicate path in subjects.tsv")
    files = tree(source)
    sources = {source: files}
    actual = {unit(f) for f in files if on_main(f)}
    require(actual == set(subjects), f"Check subjects.tsv for {sorted(actual ^ set(subjects))}")
    names = {b["branch"].removeprefix("topics/") for b in data["branches"]}
    require(set(subjects.values()) <= names | {"ledger"}, "unknown subject")
    for b in data["branches"]:
        key = b["branch"].removeprefix("topics/")
        paths = {p for p, slug in subjects.items() if slug == key}
        # Keep the recorded source of unchanged topic files. Releasing one
        # paper must not write a new date-only README on eight other branches.
        prior = b.get("last_synced_main_commit")
        changed = paths != set(b["entries"]) or not prior
        if not changed and prior != source:
            if prior not in sources:
                sources[prior] = tree(prior)

            def selected(t):
                return {p: h for p, h in t.items() if unit(p) in paths or p == "PROVENANCE.md"}

            changed = selected(sources[prior]) != selected(files)
        if changed:
            b["last_synced_main_commit"] = source
        b["entries"] = sorted(paths)
    for r in rows("crosswalk.tsv"):
        require(subjects[r["path"]] == r["primary"], f"check primary for {r['path']}")
        other = r["also"].split(",")
        require(set(other) < names and r["primary"] not in other and
                len(other) == len(set(other)), f"check cross-listing for {r['path']}")
    return data


def clean(label):
    return label.replace("|", "&#124;").replace("[", "&#91;").replace("]", "&#93;")


def render(source, data, slug, mirror):
    """The same subject in a full checkout and in the filtered branch."""
    labels = data["labels"]
    units = [u for u in data["units"] if u["subject"] == slug]
    others = [u for u in data["units"] if slug in u["also"]]
    local = {u["path"] for u in units}
    def link(name, path, directory=False):
        path, _, anchor = path.partition("#")
        if not mirror:
            url = posixpath.relpath(path, INDEX + "/subjects")
        elif unit(path) in local:
            url = path
        else:
            target = "tree" if directory else "blob"
            url = f"{SITE}/{target}/main/{path}"
        return f"[{clean(name)}]({quote(url, safe='/:.-_~')}" + (f"#{anchor}" if anchor else "") + ")"

    line = [f"# {labels[slug]}", ""]
    archive = link("小题狂做", "README.md")
    guide = link("核验范围", INDEX + "/README.md")
    questions = link("按题号找定理", INDEX + "/questions.md")
    if mirror:
        line += [f"{archive} · {guide} · {questions} · [来源 {source[:10]}]({SITE}/commit/{source})",
                 "", "此分支供按领域浏览。研究文件与来源提交逐字一致。请在主库修改原件，保留本分支的独立历史。跨领域条目和公共工程链接到主库。"]
    else:
        line += [f"{archive} · {guide} · {questions} · [领域分支]({SITE}/tree/topics/{slug})"]
    line += ["", f"收录 **{len(units)}** 个主题条目，另有 {len(others)} 个跨领域入口。"
             "一行代表一个目录或一份独立稿件。标题取自其中一份材料，源码数量只用于定位。", ""]
    focused = [(u, f) for u in units for f in u["focus"]]
    if focused:
        line += ["## 按问题查找", "", "| 问题 | 范围 | 入口 |", "|---|---|---|"]
        for u,f in sorted(focused, key=lambda z:z[1]["name"].casefold()):
            target = f["target"] + (f'#L{f["line"]}' if "line" in f else "")
            label = f.get("theorem", Path(target).name)
            line.append("| " + link(f["name"], u["path"], not u["path"].endswith(".md")) +
                        " | " + f["form"] + " | " + link(label, target) + " |")
        line.append("")
    for section, caption in SECTIONS.items():
        group = [u for u in units if u["path"].startswith(section + "/")]
        if not group:
            continue
        line.extend([f"## {caption} · {len(group)}", "", "| 研究材料 | 目录与源码 |", "|---|---|"])
        for u in sorted(group, key=lambda u:u["title"].casefold()):
            p = u["path"]
            items = []
            if p != u["sample"]:
                items.append(link("目录", p, True))
            if u["lean"]:
                files = u["localFiles"]
                directory = posixpath.commonpath(files)
                items.append(link("Lean × " + str(len(files)), directory, len(files)>1))
            if u["external"]:
                files = u["external"]
                if len(files) <= 2:
                    items.extend(link(Path(f).name, f) for f in files)
                else:
                    items.append(link("关联材料", INDEX + "/questions.md#" + u["focus"][0]["key"].lower())
                                 if u["focus"] else link("关联材料", posixpath.commonpath(files), True))
            label = u["title"] or p
            line.append("| " + link(label, u["sample"]) + " | " + (" · ".join(items) or "独立稿件") + " |")
        line.append("")
    if others:
        line += ["## 交叉阅读", "", "| 主领域 | 相关条目 | 关联 |", "|---|---|---|"]
        for u in others:
            line.append("| " + link(labels[u["subject"]], INDEX+"/subjects/"+u["subject"]+".md") +
                        " | " + link(u["title"], u["path"], not u["path"].endswith(".md")) +
                        " | " + clean(u["reason"]) + " |")
        line.append("")
    return "\n".join(line).rstrip()+"\n"


def questions(data):
    line = ["# 按题号和定理查找", "",
            "[首页](../../README.md) · [本批核验与复现](README.md) · [逐题数据](focus.tsv)", "",
            "同一题的分问、不同工程、文献先例和保留假设分别列出。此表也包含便于比对的纸稿和其他工程。"
            "本批 18 组的准确范围见[核验记录](README.md)。", ""]
    items = sorted(((u, f) for u in data["units"] for f in u["focus"]),
                   key=lambda q: q[1]["name"].casefold())
    line += [" · ".join(f'[{f["name"]}](#{f["key"].lower()})' for _, f in items), ""]
    for u,f in items:
        key = f["key"].lower()
        line += [f'<a id="{key}"></a>', "", f'### {f["name"]}', ""]
        source = f["target"]
        name = f.get("theorem", Path(source).name)
        endpoint = source + (f'#L{f["line"]}' if "line" in f else "")
        links = [f'[{f["form"]} · `{name}`](../../{endpoint})',
                 f'[原目录或稿件](../../{u["path"]})',
                 f'[领域索引](subjects/{u["subject"]}.md)']
        line += [" · ".join(links), "", f["limits"], ""]
        if len(u["external"]) > 2 and f == u["focus"][0]:
            files = [f'[{Path(x).name}](../../{x})' for x in u["external"] if x != source]
            line += ["另见 " + " · ".join(files), ""]
    return "\n".join(line).rstrip()+"\n"


def put(args, payload):
    return subprocess.check_output(["git", "-C", str(ROOT), *args],
                                   input=payload).decode("ascii").strip()


def make_tree(records):
    return put(["mktree", "-z"], b"".join(
        meta + b"\t" + name.encode("utf8") + b"\0" for name, meta in sorted(records.items())))


def meta(kind, oid):
    return (("040000 tree " if kind == "tree" else "100644 blob ") + oid).encode("ascii")


def prepare(name, parent, source, paths, readme, files, nodes, old):
    # Reuse whole source subtrees. Neither the worktree nor Git's index
    # participates in producing the filtered commits.
    for p, blob in old.items():
        if p == "README.md":
            continue
        require(p in files, f"{name} contains a path missing from the source: {p}")
        if files[p] != blob:
            history = text("rev-list", "--objects", source, "--", p).splitlines()
            require(any(h.split(" ", 1)[0] == blob for h in history),
                    f"{name} contains an independent change to {p}")
    groups = defaultdict(dict)
    for p in paths:
        folder, basename = p.split("/", 1)
        groups[folder][basename] = nodes[p]
    root = {s: meta("tree", make_tree(g)) for s,g in groups.items()}
    root["README.md"] = meta("blob", put(["hash-object", "-w", "--stdin"], readme.encode("utf8")))
    root["PROVENANCE.md"] = nodes["PROVENANCE.md"]
    snapshot = make_tree(root)
    if snapshot == text("rev-parse", parent+"^{tree}").strip():
        return parent
    msg = f"Refresh {name} from {source[:12]} and index {len(paths)} entries\n\nSource: {source}\n"
    return put(["commit-tree", snapshot, "-p", parent], msg.encode("ascii"))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source", help="full main commit, default to manifest snapshot")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--write-index", action="store_true", help="refresh the manifest and Markdown pages")
    mode.add_argument("--prepare", type=Path, metavar="JSON", help="write local Git objects and proposed SHAs")
    mode.add_argument("--check", action="store_true", help="compare origin topic trees and generated pages")
    args = ap.parse_args()
    require(__debug__, "run without -O to keep the inventory assertions enabled")
    src = args.source or json.loads((ROOT / MANIFEST).read_text("utf-8-sig"))["source_main_commit"]
    source = text("rev-parse", "--verify", src+"^{commit}").strip()
    manifest = manifest_for(source)
    remote = remote_refs()
    names = {b["branch"] for b in manifest["branches"]}
    require(names == {n for n in remote if n.startswith("topics/")}, "fetch and check the topic branch names")
    # The source is pinned independently of later navigation-only commits.
    refs = {**remote, "main":source, DEV:source}
    data = scan(refs, manifest)
    require(not data["duplicateEntries"] and not data["unassigned"], "incomplete manifest")
    pages = {ROOT / MANIFEST: json.dumps(manifest, ensure_ascii=False, indent=2)+"\n",
             HERE / "questions.md": questions(data)}
    readmes = {}
    for b in manifest["branches"]:
        slug = b["branch"].removeprefix("topics/")
        pages[HERE / "subjects" / (slug+".md")] = render(source, data, slug, False)
        readmes[b["branch"]] = render(b["last_synced_main_commit"], data, slug, True)
    for path, content in pages.items():
        if args.write_index:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf8", newline="\n")
        elif args.prepare or args.check:
            require(path.is_file() and path.read_text("utf-8-sig") == content,
                    f"stale index {path}, run --write-index")
    files = tree(source)
    if args.prepare:
        require(not args.prepare.exists(), "choose a fresh filename for the commit plan")
        nodes = {}
        for record in git("ls-tree", "-rtz", source).split(b"\0"):
            if record:
                details, raw = record.split(b"\t", 1)
                nodes[raw.decode("utf8")] = details
    if args.check:
        current = tree(remote["main"])
        def scoped(t):
            return {f:h for f,h in t.items() if on_main(f) or f == "PROVENANCE.md" or
                    f.startswith("research-audits/") and not f.startswith(INDEX+"/") and f != MANIFEST}
        require(scoped(current)==scoped(files), "main research files changed since the indexed source")
        for path, content in pages.items():
            name = path.relative_to(ROOT).as_posix()
            require(text("show", remote["main"]+":"+name) == content, f"main differs at {name}")
    for b in manifest["branches"]:
        name = b["branch"]
        parent = remote[name]
        paths = set(b["entries"])
        expected = {p:h for p,h in files.items() if unit(p) in paths or p == "PROVENANCE.md"}
        if args.prepare:
            refs[name] = prepare(name, parent, source, paths, readmes[name], files, nodes, tree(parent))
        got = tree(refs[name])
        got.pop("README.md")
        different = sum(expected.get(p)!=got.get(p) for p in set(expected)|set(got))
        indexed = text("show", refs[name]+":README.md") == readmes[name]
        print(name, len(paths), "entries,", different, "file differences, index", "OK" if indexed else "stale")
        if args.prepare or args.check:
            require(different == 0 and indexed, f"mirror check failed for {name}")
    if args.prepare:
        plan = {"source":source, "parents":{n:remote[n] for n in sorted(names)},
                "topics":{n:refs[n] for n in sorted(names)}}
        args.prepare.write_text(json.dumps(plan, indent=2)+"\n", encoding="utf8")
    print(len(data["units"]), "primary entries. No refs changed.")


if __name__ == "__main__":
    main()
