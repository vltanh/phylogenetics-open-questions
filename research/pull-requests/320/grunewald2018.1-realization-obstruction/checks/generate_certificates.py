"""Regenerate literal graph data and finite proof declarations; never invokes Lean."""
from pathlib import Path
import importlib.util

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("rec", ROOT / "recognize.py")
rec = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rec)

def triple(t):
    return "(" + ", ".join(map(str, t)) + ")"

def fs(ts):
    return "{" + ", ".join(map(triple, ts)) + "}"

data = "import TripletRealization.Defs\n\nnamespace TripletRealization\n\n"
proof = """import TripletRealization.Core
import TripletRealization.GraphData

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace TripletRealization

"""
for tag, (n, e) in [("8", rec.necklace(4)), ("21", rec.repaired_example())]:
    ts, cs = rec.verify_graph(n, e)
    roots = [x[0] for x in cs]
    parents = [x[1] for x in cs]
    ranks = [x[2] for x in cs]
    data += f"def edges{tag} : List (ℕ × ℕ) := " + str(sorted(e)) + "\n\n"
    data += f"def graph{tag} : Graph {n} := graphOfEdges {n} edges{tag}\n\n"
    data += f"def triangles{tag} : Finset (Triple {n}) := " + fs(ts) + "\n\n"
    data += (
        f"def certificate{tag} : DeletionCertificate {n} :=\n"
        f"  certificateOfLists {n} (by decide)\n    " + str(roots)
        + "\n    " + str(parents) + "\n    " + str(ranks) + "\n\n"
    )
    proof += f"theorem graph{tag}_simple : Simple graph{tag} := by decide\n\n"
    proof += f"theorem graph{tag}_triangles : triangles graph{tag} = triangles{tag} := by decide\n\n"
    proof += (
        f"theorem graph{tag}_triangle_count : (triangles graph{tag}).card = {len(ts)} := by\n"
        f"  rw [graph{tag}_triangles]\n  decide\n\n"
    )
    proof += (
        f"theorem graph{tag}_decomposition : TriangularDecomposition graph{tag} := by\n"
        f"  unfold TriangularDecomposition\n  rw [graph{tag}_triangles]\n  decide\n\n"
    )
    proof += f"theorem graph{tag}_certificate : CertificateValid graph{tag} certificate{tag} := by decide\n\n"
    proof += (
        f"theorem graph{tag}_twoConnected : TwoConnected graph{tag} :=\n"
        f"  certificate_twoConnected (by decide) graph{tag}_simple graph{tag}_certificate\n\n"
    )
    if n == 21:
        bad = [t for t in ts if max(t) < 15]
        data += "def obstruction21 : Finset (Triple 21) := " + fs(bad) + "\n\n"
        proof += (
            "theorem obstruction21_subset : obstruction21 ⊆ triangles graph21 := by\n"
            "  rw [graph21_triangles]\n  decide\n\n"
            "theorem obstruction21_nonempty : obstruction21.Nonempty := by decide\n\n"
            "theorem obstruction21_counts : obstruction21.card = 15 ∧\n"
            "    (unionVertices obstruction21).card = 15 := by decide\n\n"
        )
data += "end TripletRealization\n"
proof += "end TripletRealization\n"
(ROOT / "lean/TripletRealization/GraphData.lean").write_text(data)
(ROOT / "lean/TripletRealization/Certificates.lean").write_text(proof)
print("Wrote literal graph data and certificate declarations; no Lean compilation.")
