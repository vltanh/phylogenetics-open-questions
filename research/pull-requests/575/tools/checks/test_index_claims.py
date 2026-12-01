"""Synthetic tests for the claim index; no legacy migration or research proof is assumed."""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

SPEC = importlib.util.spec_from_file_location("index_claims", Path(__file__).resolve().parents[1] / "scripts" / "index_claims.py")
index_claims = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(index_claims)


class ClaimIndexTest(unittest.TestCase):
    def test_validation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "contributors.tsv").write_text("id\tname\tgithub\torcid\tproject_role\nvltanh\tThe-Anh Vu-Le\t\t\tMaintainer\n", encoding="utf-8")
            (root / "questions.tsv").write_text("id\nsource2026.1\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "migration is not active"):
                index_claims.render(root)
            p = root / "answers/source2026.1/vltanh-test"
            p.mkdir(parents=True)
            (p / "README.md").write_text("Synthetic test", encoding="utf-8")
            (p / "VERIFICATION.md").write_text("Synthetic test", encoding="utf-8")
            c = dict(
                schema_version=1, question_id="source2026.1", claim_id="vltanh-test",
                title="Test claim", kind="proof", coverage="partial", lifecycle="active",
                claimants=["vltanh"], authors=["vltanh"],
                credits=[dict(contributor_id="vltanh", roles=["investigation"], description="test")],
                automation=[], scope="test", limitations="other cases unresolved",
                settles=[], advances=["source2026.1"],
                review=dict(status="not-reviewed", reviewers=[], notes="No human review"),
                verification={k: dict(state="not-run", evidence="") for k in index_claims.CHECKS},
                provenance=dict(license="Apache-2.0", sources=[dict(citation="Test", location="Q1")],
                                related_claims=[], pull_requests=[], revisions=[]),
                palomar=[],
            )

            def put():
                (p / "claim.json").write_text(json.dumps(c), encoding="utf-8")

            put()
            data, count = index_claims.render(root)
            self.assertEqual(count, 1)
            self.assertIn("source2026.1/vltanh-test", data)
            c["claimants"] = ["unknown"]
            put()
            with self.assertRaisesRegex(ValueError, "unknown IDs"):
                index_claims.render(root)
            c["claimants"] = ["vltanh"]
            c["coverage"] = "complete"
            put()
            with self.assertRaisesRegex(ValueError, "complete coverage"):
                index_claims.render(root)
            c["coverage"] = "partial"
            c["verification"]["lean_build"]["state"] = "passed"
            put()
            with self.assertRaisesRegex(ValueError, "needs evidence"):
                index_claims.render(root)


if __name__ == "__main__":
    unittest.main()
