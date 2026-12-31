#!/usr/bin/env python3
"""Build the bilingual ranking site from reviewed JSON-lines records.

No inferred score is substituted for missing evidence; source manuscripts are
copied only from tracked archive paths. The manifest is the coverage baseline.
"""

import argparse
import collections
import csv
import hashlib
import json
import re
import shutil
import subprocess
from datetime import datetime, timezone
from decimal import Decimal
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("--repo", default=".", type=Path)
p.add_argument("--ratings", type=Path)
p.add_argument("--assets", type=Path)
p.add_argument("--out", type=Path, required=True)
p.add_argument("--snapshot")
a = p.parse_args()
repo = a.repo.resolve()
ratings = (a.ratings or repo / "score-site" / "ratings").resolve()
assets = (a.assets or repo / "score-site" / "web").resolve()
out = a.out.resolve()
out.mkdir(parents=True, exist_ok=True)
if not a.snapshot:
    try:
        a.snapshot = subprocess.check_output(
            ["git", "-C", str(repo), "rev-parse", "--verify", "HEAD"], text=True, stderr=subprocess.DEVNULL
        ).strip()
    except (OSError, subprocess.CalledProcessError):
        a.snapshot = "main"
for f in assets.iterdir():
    if f.is_file() and f.suffix in {".html", ".css", ".js", ".svg", ".ico"}:
        content = f.read_bytes()
        (out / f.name).write_bytes(content if f.suffix == ".ico" else content.replace(b"\r\n", b"\n"))


# Fingerprint styles, scripts, icons and preloaded data after generating the archive.
def version_asset(match):
    name = match[2]
    revision = hashlib.sha256((out / name).read_bytes()).hexdigest()[:12]
    return f'{match[1]}="{name}?v={revision}"'


# These reading estimates are independent of the importance rubric. If the
# argument, assumptions or result changes, ask for a new estimate by omission.
def basis(row):
    fields = ("title_zh", "assumptions_zh", "proof_summary_zh", "result_zh", "status")
    material = "\x1f".join(row.get(k) or "" for k in fields)
    return hashlib.sha256(material.encode()).hexdigest()[:12]


def range_priority(row):
    """A valid evidence interval takes precedence over a point estimate."""
    span = row.get("score_range")
    if not (isinstance(span, list) and len(span) == 2 and all(type(v) in (int, float) for v in span)):
        return None
    lo, hi = span
    if not 0 <= lo <= hi <= 5:
        return None
    if lo >= 4.2:
        return "yes"
    return "pending" if hi >= 4.2 else "no"


levels = {}
annotations = repo / "score-site/difficulty.tsv"
if annotations.is_file():
    with annotations.open(encoding="utf-8", newline="") as file:
        for item in csv.DictReader(file, delimiter="\t"):
            key = item["id"]
            if (
                key in levels
                or not key
                or item["level"] not in {"1", "2", "3", "4", "5"}
                or not re.fullmatch("[a-f0-9]{12}", item["basis"])
            ):
                raise ValueError(f"Invalid or repeated difficulty annotation: {key}")
            levels[key] = (int(item["level"]), item["basis"])
manifest = json.loads((repo / "research-audits/TopicBranchManifest.json").read_text(encoding="utf-8"))
entries = {e: b["branch"].split("/")[-1] for b in manifest["branches"] for e in b["entries"]}
try:
    tracked = set(subprocess.check_output(["git", "-C", str(repo), "ls-files", "-z"]).decode().split("\0"))
except (OSError, subprocess.CalledProcessError, UnicodeDecodeError):
    tracked = set()
records = []
ids = {}
errors = []
duplicate_ids = []
summary_status = collections.Counter()
scored = {"complete", "subquestion", "scoped", "conditional"}
for f in sorted(ratings.glob("*.jsonl")):
    for ln, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            continue
        try:
            r = json.loads(line)
        except json.JSONDecodeError as e:
            errors.append(f"{f.name}:{ln}: {e}")
            continue
        if not isinstance(r, dict) or not r.get("entry") or not r.get("id"):
            errors.append(f"{f.name}:{ln}: missing entry/id")
            continue
        if r["id"] in ids:
            duplicate_ids.append(r["id"])
            continue
        ids[r["id"]] = f.name
        r["subject"] = entries.get(r["entry"], "additional")
        if r.get("status") is None:
            r["status"] = "uncertain"
        if r["id"] in levels:
            level, fingerprint = levels[r["id"]]
            if basis(r) == fingerprint:
                r["difficulty"] = level
        summary_status[r["status"]] += 1
        # Only compute from explicit numeric axes, never from legacy one-dimensional values.
        v = [r.get(k) for k in ["K", "A", "I", "D", "T"]]
        r["total"] = None
        r["effective_A"] = None
        r["over_threshold"] = None
        eligible = r["status"] in scored and r.get("score_status") != "suspended"
        if eligible and all(type(x) in (int, float) and 0 <= x <= 5 for x in v):
            k, raw, i, d, t = (Decimal(str(x)) for x in v)
            eff = raw * min(Decimal(5), k + 1) / 5
            total = (k + eff + i + d + t) / 5
            r["effective_A"] = float(eff)
            r["total"] = float(total)
            r["score_exact"] = str(total)
            r["over_threshold"] = range_priority(r) or ("yes" if total >= Decimal("4.20") else "no")
            if r.get("score_status") not in {
                "independent",
                "provisional",
                "dual_review",
                "disputed",
                "pending",
                "suspended",
            }:
                r["score_status"] = "provisional"
            # Preserve historical ratings. The displayed review state is derived in calibration.js.
            if total >= Decimal("4.50") and r["score_status"] != "dual_review":
                r["requires_second_review"] = True
                if r["score_status"] == "independent":
                    r["score_status"] = "provisional"
        else:
            r["score_status"] = r.get("score_status") or "pending"
            if eligible and (decision := range_priority(r)):
                r["over_threshold"] = decision
                if r["score_status"] not in {"provisional", "disputed", "pending", "suspended"}:
                    r["score_status"] = "provisional"
        # Read only repository-tracked proof files. Directory links remain links.
        proof = r.get("proof_path")
        r["proof_local"] = None
        if isinstance(proof, str) and proof:
            proof = proof.split("#")[0].lstrip("./")
            src = repo / proof
            try:
                safe = src.resolve().is_relative_to(repo)
            except (OSError, RuntimeError, ValueError):
                safe = False
            if (
                safe
                and proof in tracked
                and src.is_file()
                and src.suffix.lower() in {".md", ".lean", ".txt", ".tex", ".pdf"}
                and src.stat().st_size < 20_000_000
            ):
                base = (
                    hashlib.sha256(proof.encode()).hexdigest()[:14]
                    + "-"
                    + re.sub(r"[^A-Za-z0-9._-]", "_", src.name)
                )
                dpth = out / "proofs" / base
                dpth.parent.mkdir(exist_ok=True)
                shutil.copyfile(src, dpth)
                r["proof_local"] = "proofs/" + base
        records.append(r)
reviewed = {r["entry"] for r in records if r["entry"] in entries}
complete = [r for r in records if r["status"] in {"complete", "subquestion"}]
other = [r for r in records if r["status"] in {"scoped", "conditional"}]
ranked = [r for r in records if r["total"] is not None]
interval_only = [r for r in records if r["total"] is None and r.get("over_threshold") is not None]
evaluated = ranked + interval_only
records.sort(key=lambda r: (r["total"] is None, -(r["total"] or 0), r["id"]))
coverage = {
    "entries_total": len(entries),
    "entries_reviewed": len(reviewed),
    "contributions_scored": len(evaluated),
    "exact_score_count": len(ranked),
    "interval_only_count": len(interval_only),
    "complete_candidates": len(complete),
    "scope_or_conditional": len(other),
    "above_priority": sum(r["over_threshold"] == "yes" for r in evaluated),
    "independent_scores": sum(r["score_status"] in ("independent", "dual_review") for r in ranked),
    "pending_review_entries": len(entries) - len(reviewed),
    "statuses": dict(summary_status),
    "is_complete": len(reviewed) == len(entries) and not errors and not duplicate_ids,
}
result = {
    "generated_at": datetime.now(timezone.utc).isoformat(timespec="seconds"),
    "snapshot_commit": a.snapshot,
    "coverage": coverage,
    "records": records,
    "validation": {"invalid_records": errors, "duplicate_ids": duplicate_ids},
}
(out / "score-data.json").write_text(
    json.dumps(result, ensure_ascii=False, separators=(",", ":")), encoding="utf-8"
)
index = out / "index.html"
if index.exists():
    html = re.sub(
        r'(href|src)="([\w.-]+\.(?:css|js|svg|json))(?:\?v=[\w.-]+)?"',
        version_asset,
        index.read_text(encoding="utf-8"),
    )
    index.write_bytes(html.encode("utf-8"))

(out / ".nojekyll").touch()
print(json.dumps(coverage, ensure_ascii=False))
print("Errors:", errors[:10], "Duplicate IDs:", duplicate_ids[:10])
if errors:
    raise SystemExit(1)
