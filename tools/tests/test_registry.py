import copy
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import registry


class RegistryTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        shutil.copytree(ROOT / "schemas", self.root / "schemas")
        shutil.copy(ROOT / "contributors.json", self.root)
        self.q = json.loads((ROOT / "tools/templates/question.json").read_text())
        self.a = json.loads((ROOT / "tools/templates/answer.json").read_text())
        self.qpath = self.root / "questions" / self.q["id"] / "question.json"
        self.apath = self.qpath.parent / "answers" / self.a["id"] / "answer.json"
        self.write(self.qpath, self.q)

    def tearDown(self):
        self.tmp.cleanup()

    def write(self, path, value):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(registry.dump(value), encoding="utf-8")

    def external(self):
        a = copy.deepcopy(self.a)
        a["claimants"] = []
        a["authors"] = [{"name": "External author"}]
        a["locations"] = [{"type": "paper", "url": "https://example.org/paper", "citation": "Example paper", "locator": "Theorem 2"}]
        return a

    def test_question_and_external_answer(self):
        people, q, a = registry.read_registry(self.root)
        self.assertEqual(len(q), 1)
        self.assertEqual(len(a), 0)
        self.write(self.apath, self.external())
        people, q, a = registry.read_registry(self.root)
        self.assertEqual(len(a), 1)
        self.assertEqual(len(registry.make_index(people, q, a)["questions"][0]["answer_ids"]), 1)

    def test_wrong_coverage(self):
        a = self.external()
        a["coverage"] = "complete"
        self.write(self.apath, a)
        with self.assertRaisesRegex(ValueError, "inconsistent complete coverage"):
            registry.read_registry(self.root)

    def test_unknown_contributor(self):
        self.q["contributors"][0]["id"] = "unknown"
        self.write(self.qpath, self.q)
        with self.assertRaisesRegex(ValueError, "unknown contributor"):
            registry.read_registry(self.root)

    def test_evidence(self):
        a = self.external()
        a["verification"]["lean_build"]["state"] = "passed"
        self.write(self.apath, a)
        with self.assertRaisesRegex(ValueError, "outcome needs evidence"):
            registry.read_registry(self.root)

    def test_local_package(self):
        self.write(self.apath, self.a)
        with self.assertRaisesRegex(ValueError, "missing README"):
            registry.read_registry(self.root)
        for f in ("README.md", "VERIFICATION.md"):
            (self.apath.parent / f).touch()
        (self.apath.parent / "lean").mkdir()
        registry.read_registry(self.root)

    def test_import_preserves_legacy_coverage(self):
        q = dict(id="paper2026.1", hub="trees", family="quartets", paper="Example", authors="Example authors", year="2026", link="https://example.org/paper", part="open question", kind="theoretical", question="Does P hold?", where="Section 2", status="partial", known="A partial bound", drafts="drafts/example", works="")
        d = {"Directory": "drafts/example", "Draft": "A partial bound", "Question": q["id"], "Settles": "", "Advances": q["id"], "Review": "Verified", "Lean imports": "", "Representative Lean declarations": "", "Scope of verification": "Bound only."}
        records, report = registry.import_records([q], [d], [], [], "a"*40, {"drafts/example"})
        self.assertEqual(report["question_count"], 1)
        self.assertEqual(report["answer_count"], 1)
        for path, record in records.items():
            self.write(self.root / path, record)
        _, _, answers = registry.read_registry(self.root)
        a = next(iter(answers.values()))
        self.assertEqual(a["coverage"], "partial")
        self.assertEqual(a["verification"]["lean_build"]["state"], "unknown")
        self.assertEqual(a["locations"][0]["commit"], "a"*40)


if __name__ == "__main__":
    unittest.main()
