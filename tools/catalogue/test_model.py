import unittest
from index import build_index
from migrate import build_result, tsv
from model import fingerprint, derived_status

class CatalogueTests(unittest.TestCase):
    def test_resolution_and_extension(self):
        d={"questions":{"q":{"id":"q","statement":"Question","status":"open","status_basis":{"type":"derived","note":"test"}}},"answers":{"a":{"id":"a","status":"established"},"b":{"id":"b","status":"claimed"}},"relationships":{"r":{"id":"r","question_id":"q","answer_id":"a","type":"resolution"},"s":{"id":"s","question_id":"q","answer_id":"b","type":"extension"}},"formalizations":{},"permissions":{"v":{"active":True}},"verifications":{}}
        def assess(key,target,outcome):
            d["verifications"][key]={"type":"answer_fidelity","target_id":target,"independent":True,"outcome":outcome,"verifier_id":"v","revision":{"target_sha256":fingerprint(d,"answer_fidelity",target)}}
        assess("v1","s","passed"); self.assertEqual(derived_status(d,"q"),"open")
        assess("v2","r","passed"); self.assertEqual(derived_status(d,"q"),"solved")
        d["questions"]["q"]["status"]="solved"; self.assertEqual(derived_status(d,"q"),"solved")
        assess("v3","r","substantive_discrepancy"); self.assertEqual(derived_status(d,"q"),"open")
        d["permissions"]["v"]["active"]=False; self.assertEqual(derived_status(d,"q"),"open")
        d["questions"]["q"]["statement"]="Changed"; self.assertEqual(derived_status(d,"q"),"open")

    def test_index_links_each_target_type(self):
        d = {
            "questions": {"q": {"id": "q"}},
            "answers": {"a": {"id": "a"}},
            "relationships": {"rel": {"id": "rel", "question_id": "q", "answer_id": "a"}},
            "formalizations": {
                "stmt": {"id": "stmt", "target_type": "question", "target_id": "q"},
                "proof": {"id": "proof", "target_type": "answer", "target_id": "a"},
            },
        }
        indexed = build_index(d)
        self.assertEqual(indexed["questions"]["q"]["formalization_ids"], ["stmt"])
        self.assertEqual(indexed["answers"]["a"]["formalization_ids"], ["proof"])
        self.assertEqual(indexed["questions"]["q"]["relationship_ids"], ["rel"])
        self.assertEqual(indexed["answers"]["a"]["relationship_ids"], ["rel"])
        self.assertNotIn("relationship_ids", d["questions"]["q"])

    def test_literal_tsv_and_build_followup(self):
        self.assertEqual(tsv(['id\tquestion', 'q\t"quoted"']), [{"id": "q", "question": '"quoted"'}])
        with self.assertRaises(ValueError):
            tsv(["id\tquestion", "q\tstatement\textra"])
        row = {"Initial build": "Compilation failed", "Follow-up": "Passed and axiom-audited (16 targets)"}
        self.assertEqual(build_result(row), "passed_and_axiom_audited")
        row["Follow-up"] = ""
        self.assertEqual(build_result(row), "failed")

if __name__=="__main__": unittest.main()
