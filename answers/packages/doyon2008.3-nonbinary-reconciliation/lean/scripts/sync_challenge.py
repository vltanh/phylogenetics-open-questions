#!/usr/bin/env python3
"""Generate independent statements and exact matching solution wrappers.

--check compares committed text without running Lean. It is not elaboration,
kernel validation, or a replacement for the configured Comparator.
"""
from pathlib import Path
import argparse
import json

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ("global_iff_local", "HardRecon.Tree.global_iff_local", """
    {C : Type*} (allow : Tree → C → Prop) (rel : C → C → Prop)
    (htrans : ∀ {a b c : C}, rel a b → rel b c → rel a c)
    (t : Tree) (a : Tree.Assignment C t) :
    Tree.Global allow rel t a ↔ Tree.Local allow rel t a""",
     "(allow := allow) (rel := rel) htrans t a"),
    ("nonbinary_not_duplication", "HardRecon.Tree.nonbinary_not_duplication", """
    (s : SpeciesTree) {stem : Bool} {n : ℕ} (f : Fin (n + 2) → Tree)
    (hn : n ≠ 0) (c : s.State stem) (h : Tree.allowed s (.node n f) c) :
    c.val.edge = false""", "s f hn c h"),
    ("daughter_witness_unique", "HardRecon.Tree.daughter_witness_unique", """
    (s : SpeciesTree) (p : Path) {n : ℕ} (f : Fin (n + 2) → Tree)
    (b c : Fin (n + 2) → Path)
    (hb : ∀ i, b i ∈ s.children p ∧ Tree.commonAncestor (b i) (f i))
    (hc : ∀ i, c i ∈ s.children p ∧ Tree.commonAncestor (c i) (f i)) : b = c""",
     "s p f b c hb hc"),
    ("child_image_in_daughter", "HardRecon.Tree.child_image_in_daughter", """
    (s : SpeciesTree) {stem : Bool} {n : ℕ} (f : Fin (n + 2) → Tree)
    (c : s.State stem) (a : (i : Fin (n + 2)) → Tree.Assignment (s.State stem) (f i))
    (h : Tree.Local (Tree.allowed s) (fun c d => compatible c.val d.val) (.node n f) (c, a))
    (he : c.val.edge = false) (b : Fin (n + 2) → Path)
    (hb : ∀ i, b i ∈ s.children c.val.path ∧ Tree.commonAncestor (b i) (f i)) :
    ∀ i, b i <+: (Tree.root (f i) (a i)).val.path""", "s f c a h he b hb"),
    ("missing_daughters", "HardRecon.missing_daughters", """
    {I B : Type*} [Fintype I] [DecidableEq B] (U : Finset B) (b : I → B)
    (hinj : Function.Injective b) (hb : ∀ i, b i ∈ U) :
    (U \\ Finset.univ.image b).card = U.card - Fintype.card I ∧ Fintype.card I ≤ U.card""",
     "U b hinj hb"),
    ("edgeLoss_first_daughter", "HardRecon.edgeLoss_first_daughter", """
    (s : SpeciesTree) {p w : Path} (d : Cell)
    (hp : p ∈ s.vertices) (hw : w ∈ s.children p) (hwd : w <+: d.path) :
    s.edgeLoss ⟨p, true⟩ d = (s.children p).card - 1 + s.edgeLoss ⟨w, true⟩ d""",
     "s d hp hw hwd"),
    ("child_decomposition", "HardRecon.Tree.child_decomposition", """
    {C : Type*} [Fintype C] (allow : Tree → C → Prop) (rel : C → C → Prop)
    {n : ℕ} (f : Fin (n + 2) → Tree) (c : C) (hc : allow (.node n f) c) :
    Nonempty (
      {a : Tree.Assignment C (.node n f) // Tree.Local allow rel (.node n f) a ∧
        Tree.root (.node n f) a = c}
      ≃ ((i : Fin (n + 2)) → {a : Tree.Assignment C (f i) //
        rel c (Tree.root (f i) a) ∧ Tree.Local allow rel (f i) a}))""",
     "allow rel f c hc"),
    ("dp_eq_specification", "HardRecon.Tree.dp_eq_specification", """
    {C R : Type*} [Fintype C] [CommSemiring R]
    (allow : Tree → C → Prop) (rel : C → C → Prop)
    (htrans : ∀ {a b c : C}, rel a b → rel b c → rel a c)
    (v : Tree → C → R) (e : C → C → R) (t : Tree) (c : C) :
    Tree.dp allow rel v e t c = Tree.specification allow rel v e t c""",
     "allow rel htrans v e t c"),
    ("joint_coefficient", "HardRecon.Tree.joint_coefficient", """
    (s : SpeciesTree) (stem : Bool) (t : Tree) (c : s.State stem) (d l : ℕ) :
    ((Tree.jointProfile s stem t c).coeff d).coeff l = Tree.numberAtCost s stem t c d l""",
     "s stem t c d l"),
    ("hard_min_max_closed", "HardRecon.Tree.hard_min_max_closed", """
    (s : SpeciesTree) {stem : Bool} (t : Tree) (a b : Tree.Assignment (s.State stem) t)
    (ha : Tree.Global (Tree.allowed s) (fun c d => compatible c.val d.val) t a)
    (hb : Tree.Global (Tree.allowed s) (fun c d => compatible c.val d.val) t b) :
    Tree.Global (Tree.allowed s) (fun c d => compatible c.val d.val) t
      (Tree.merge (chooseMin (fun c => c.val.rank)) t a b) ∧
    Tree.Global (Tree.allowed s) (fun c d => compatible c.val d.val) t
      (Tree.merge (chooseMax (fun c => c.val.rank)) t a b)""",
     "s t a b ha hb"),
    ("median_consensus", "HardRecon.median_consensus", """
    {V : Type*} [Fintype V] (allow : V → ℕ → Prop) (edge : V → V → Prop)
    {a b c : V → ℕ} (ha : RankFeasible allow edge a) (hb : RankFeasible allow edge b)
    (hc : RankFeasible allow edge c) :
    RankFeasible allow edge (fun v => median (a v) (b v) (c v)) ∧
      ∀ z : V → ℕ,
        totalDistance a (fun v => median (a v) (b v) (c v)) +
        totalDistance b (fun v => median (a v) (b v) (c v)) +
        totalDistance c (fun v => median (a v) (b v) (c v)) ≤
        totalDistance a z + totalDistance b z + totalDistance c z""",
     "allow edge ha hb hc"),
]


def render(solution):
    out = ["import HardRecon.Main" if solution else "import HardRecon.Defs",
           "", "/- Source-reviewed, uncompiled submission draft. -/",
           "namespace HardReconChallenge", "open HardRecon", ""]
    for name, target, statement, args in TARGETS:
        out.append(f"theorem {name}{statement} := by")
        out.append(f"  exact {target} {args}" if solution else "  sorry")
        out.append("")
    out.append("end HardReconChallenge\n")
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    outputs = {
        ROOT / "palomar/HardRecon/Challenge.lean": render(False),
        ROOT / "palomar/HardRecon/Solution.lean": render(True),
        ROOT / "palomar/HardRecon/comparator.json": json.dumps({
            "challenge_module": "HardRecon.Challenge",
            "solution_module": "HardRecon.Solution",
            "theorem_names": [f"HardReconChallenge.{x[0]}" for x in TARGETS],
            "definition_names": [],
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "enable_nanoda": True,
        }, indent=2) + "\n",
        ROOT / "scripts/Audit.lean": "import HardRecon.Main\n\n" +
            "\n".join(f"#print axioms {x[1]}" for x in TARGETS) + "\n",
    }
    for p, text in outputs.items():
        if args.check:
            if not p.exists() or p.read_text() != text:
                raise SystemExit(f"out of sync: {p}")
        else:
            p.write_text(text)
    print(f"{'Checked' if args.check else 'Wrote'} {len(TARGETS)} identical statement pairs; Lean not run.")


if __name__ == "__main__":
    main()
