module

public import QfmExact.Main

@[expose] public section

namespace QfmExactChallenge

open QfmExact

/-- Lemma 1. A nonedge cut cannot terminate a pass at the checked weighted bound. -/
theorem every_weighted_pass_improves (tree : Tree) (mass : ℕ → ℕ)
    (positive : PositiveMass tree.taxa mass) (bound : TotalMass tree.taxa mass ≤ 17)
    (size : 5 ≤ tree.taxa.card) (start : Side) (moves : List ℕ)
    (nonedge : start ∉ tree.splits) (pass : Pass (Input.ofTree tree mass) start moves) :
    ∃ cut, IsPrefixCut start moves cut ∧
      (Input.ofTree tree mass).score start < (Input.ofTree tree mass).score cut := by
  exact QfmExact.every_weighted_pass_improves tree mass positive bound size start moves nonedge pass

/-- Lemma 2. Contracting a true cut preserves the complete product multiplicities. -/
theorem restriction_has_product_multiplicities (tree : Tree) (mass : ℕ → ℕ)
    (side : Side) (outside : ℕ) (edge : side ∈ tree.splits)
    (feasible : Feasible (Input.ofTree tree mass) side) (fresh : outside ∈ tree.taxa \ side) :
    ∃ child : Tree, child.taxa = insert outside side ∧
      child.splits = (tree.splits.image (fun split => split ∩ insert outside side)).filter
        (fun split => split.Nonempty ∧ split ≠ insert outside side) ∧
      ∀ q, ((Input.ofTree tree mass).restrict side outside).multiplicity q =
        (Input.ofTree child (childMass tree.taxa side mass outside)).multiplicity q := by
  exact QfmExact.restriction_has_product_multiplicities tree mass side outside edge feasible fresh

/-- Theorem 3. The output split system coincides with that of the input tree. -/
theorem bounded_qfm_recovers (tree : Tree) (mass : ℕ → ℕ) (binary : 3 ≤ tree.taxa.card)
    (positive : PositiveMass tree.taxa mass) (bound : TotalMass tree.taxa mass ≤ 17) :
    Runs (Input.ofTree tree mass) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  exact QfmExact.bounded_qfm_recovers tree mass binary positive bound

/-- Example 4. Every eligible first transfer loses score, but all full passes
attain a true maximum at a balanced edge cut. -/
theorem caterpillar_pass_escapes :
    let input := Input.ofTree caterpillar (fun _ => 1)
    let start : Side := {0, 1, 4, 5}
    start ∉ caterpillar.splits ∧ input.score start = -2 ∧
    (∀ taxon, Eligible input start ∅ taxon →
      input.score (flip start taxon) = -3) ∧
    (∀ moves, Pass input start moves →
      (∃ cut, IsPrefixCut start moves cut ∧ input.score cut = 9) ∧
      ∀ cut, IsPrefixCut start moves cut → input.score cut ≤ 9 ∧
        (input.score cut = 9 → cut ∈ caterpillar.splits ∧ cut.card = 3)) := by
  exact QfmExact.caterpillar_pass_escapes

end QfmExactChallenge
