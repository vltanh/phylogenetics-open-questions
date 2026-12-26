module

public import QfmExact.Example
public import QfmExact.Finite
public import QfmExact.Converse
public import QfmExact.Reach

@[expose] public section

namespace QfmExact

/-- Lemma 2. Contracting a true cut preserves the complete product multiplicities. -/
theorem restriction_has_product_multiplicities (tree : Tree) (mass : ℕ → ℕ)
    (side : Side) (outside : ℕ) (edge : side ∈ tree.splits)
    (feasible : Feasible (Input.ofTree tree mass) side) (fresh : outside ∈ tree.taxa \ side) :
    ∃ child : Tree, child.taxa = insert outside side ∧
      child.splits = (tree.splits.image (fun split => split ∩ insert outside side)).filter
        (fun split => split.Nonempty ∧ split ≠ insert outside side) ∧
      ∀ q, ((Input.ofTree tree mass).restrict side outside).multiplicity q =
        (Input.ofTree child (childMass tree.taxa side mass outside)).multiplicity q := by
  obtain ⟨u,ht,hs,h⟩ := contraction tree mass side outside edge fresh feasible.2.1
  exact ⟨u,ht,hs,h.count⟩

theorem glue_restrictions (tree : Tree) (side : Side) (p q : ℕ) (edge : side ∈ tree.splits)
    (hp : p ∈ tree.taxa \ side) (hq : q ∈ side) :
    let restrictTo (X : Side) := (tree.splits.image (fun split => split ∩ X)).filter
      (fun split => split.Nonempty ∧ split ≠ X)
    lift side (tree.taxa \ side) p (restrictTo (insert p side)) ∪
      lift (tree.taxa \ side) side q (restrictTo (insert q (tree.taxa \ side))) = tree.splits := by
  exact glue_projected tree side p q edge hp hq

/-- Single-transfer obstruction. Every eligible first transfer loses score, but all full passes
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
  exact escape

end QfmExact
