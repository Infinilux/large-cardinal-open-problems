"""Run with Python 3.10+ from any directory. Exercises the static export."""

import hashlib
import json
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent


class StaticExport(unittest.TestCase):
    def build(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        subprocess.run(["git", "init", "-q", str(root)], check=True)
        subprocess.run(
            [
                "git",
                "-C",
                str(root),
                "-c",
                "user.name=build-test",
                "-c",
                "user.email=test@example.invalid",
                "commit",
                "-q",
                "--allow-empty",
                "-m",
                "test",
            ],
            check=True,
        )
        self.snapshot = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
        folder = root / "ratings"
        folder.mkdir()
        base = {
            "entry": "e",
            "K": 4.5,
            "A": 5,
            "I": 4.5,
            "D": 4,
            "T": 4.5,
            "status": "complete",
            "score_status": "independent",
        }
        cases = {
            "lower": {"T": 4.4},
            "line": {},
            "reviewed": {"score_status": "dual_review"},
            "straddles": {"D": None, "score_range": [4.1, 4.2]},
            "unknown": {"K": None},
            "suspended": {"score_status": "suspended", "score_range": [4, 5]},
            "small": {"K": 2.5, "A": 3.5},
            "utf": {"title_zh": "集合论与 𝔭"},
        }
        (folder / "cases.jsonl").write_text(
            "\n".join(json.dumps({**base, **v, "id": k}, ensure_ascii=False) for k, v in cases.items()),
            encoding="utf-8",
        )
        out = root / "assets"
        self.out = out
        (root / "score-site").mkdir()
        (root / "research-audits").mkdir()
        (root / "research-audits/TopicBranchManifest.json").write_text('{"branches":[]}', encoding="utf-8")
        (root / "score-site/difficulty.tsv").write_text(
            "id\tlevel\tbasis\nline\t3\t69075a44087f\nutf\t4\t69075a44087f\n", encoding="utf-8"
        )
        subprocess.run(
            [
                sys.executable,
                str(HERE / "build.py"),
                "--repo",
                str(root),
                "--ratings",
                str(folder),
                "--out",
                str(out),
                "--assets",
                str(HERE / "web"),
            ],
            check=True,
            stdout=subprocess.PIPE,
        )
        rows = json.loads((out / "score-data.json").read_text(encoding="utf-8"))["records"]
        return {r["id"]: r for r in rows}

    def test_changed_material_invalidates_estimate_and_missing_stays_unknown(self):
        rows = self.build()
        self.assertEqual(rows["line"].get("difficulty"), 3)
        self.assertIsNone(rows["utf"].get("difficulty"))
        self.assertIsNone(rows["lower"].get("difficulty"))

    def test_page_does_not_reuse_a_previous_scripts_cache_key(self):
        self.build()
        html = (self.out / "index.html").read_text(encoding="utf-8")
        assets = re.findall(r'(?:src|href)="([\w.-]+\.(?:css|js|svg|json))(?:\?v=([^"]+))?"', html)
        self.assertIn("score-data.json", dict(assets))
        self.assertIn("mark.svg", dict(assets))
        for name, key in assets:
            self.assertEqual(hashlib.sha256((self.out / name).read_bytes()).hexdigest()[:12], key, name)

    def test_snapshot_and_suspended(self):
        rows = self.build()
        self.assertEqual(
            json.loads((self.out / "score-data.json").read_text(encoding="utf-8"))["snapshot_commit"],
            self.snapshot,
        )
        self.assertIsNone(rows["suspended"]["total"])
        self.assertIsNone(rows["suspended"]["over_threshold"])
        self.assertEqual(rows["suspended"]["score_status"], "suspended")

    def test_only_450_needs_a_second_review(self):
        rows = self.build()
        self.assertFalse(rows["lower"].get("requires_second_review"))
        self.assertTrue(rows["line"]["requires_second_review"])
        self.assertEqual(rows["line"]["score_status"], "provisional")
        self.assertFalse(rows["reviewed"].get("requires_second_review"))
        self.assertEqual(rows["reviewed"]["score_status"], "dual_review")
        self.assertEqual(rows["straddles"]["over_threshold"], "pending")
        self.assertIsNone(rows["straddles"]["total"])
        self.assertIsNone(rows["unknown"]["over_threshold"])
        self.assertEqual(rows["small"]["effective_A"], 2.45)
        self.assertEqual(rows["utf"]["title_zh"], "集合论与 𝔭")


if __name__ == "__main__":
    unittest.main()
