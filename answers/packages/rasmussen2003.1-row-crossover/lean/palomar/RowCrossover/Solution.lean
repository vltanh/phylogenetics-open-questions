import RowCrossover.Results

namespace RowCrossoverSolution

open RowCrossover

/-- Theorem 1: the masks respecting every probability row are exactly the row masks. -/
theorem row_mask_characterization {R : Type} {J : R → Type} [∀ r, Fintype (J r)]
    (hne : ∀ r, Nonempty (J r)) (m : ScalarMask R J) :
    (RowConstant m ↔ ∀ x y, RawValid x → RawValid y →
      RawValid (breed m x y) ∧ normalize (breed m x y) = breed m (normalize x) (normalize y)) ∧
    (RowConstant m ↔ ∀ x y, Stochastic x → Stochastic y → Stochastic (breed m x y)) := by
  exact RowCrossover.row_mask_characterization hne m

/-- Theorem 1: the second child uses a row mask, and each inherits coordinate bounds. -/
theorem complementary_masks_and_bounds {R : Type} {J : R → Type}
    [∀ r, Fintype (J r)] (m : ScalarMask R J) (hrow : RowConstant m)
    (x y lo hi loEval hiEval : RowTable R J)
    (hx : RawValid x) (hy : RawValid y)
    (hxb : WithinBox lo hi x) (hyb : WithinBox lo hi y)
    (hxe : WithinBox loEval hiEval (normalize x))
    (hye : WithinBox loEval hiEval (normalize y)) :
    RowConstant (complement m) ∧
    (∀ c ∈ ({m, complement m} : Set (ScalarMask R J)),
      WithinBox lo hi (breed c x y) ∧ WithinBox loEval hiEval (normalize (breed c x y))) := by
  exact RowCrossover.complementary_masks_and_bounds m hrow x y lo hi loEval hiEval hx hy hxb hyb hxe hye

/-- Theorem 2: failing absorption is witnessed by a fixed mask reaching the greatest trap. -/
theorem all_masks_end_iff_no_reachable_trap {V : Type} [Fintype V]
    (S : Supports V) (t b : V) (hrows : ∀ p s, s ≠ t → (S p s).Nonempty) :
    (∀ m, EndsFrom (selectedSupport S m) t b) ↔
      ∀ s ∈ greatestTrap S t, ¬ Relation.ReflTransGen (unionArc S t) b s := by
  exact RowCrossover.all_masks_end_iff_no_reachable_trap S t b hrows

/-- Theorem 2: a deletion step cannot remove a vertex of any trap. -/
theorem deletion_preserves_traps {V : Type} [DecidableEq V] (S : Supports V)
    (t s : V) (A B : Finset V) (htrap : Trap S t B) (hsub : B ⊆ A)
    (hesc : BothEscape S A s) : B ⊆ A.erase s := by
  exact RowCrossover.deletion_preserves_traps S t s A B htrap hsub hesc

/-- Theorem 2: a terminal deletion set containing all traps is the greatest trap. -/
theorem stable_deletion_is_greatest {V : Type} [Fintype V] (S : Supports V)
    (t : V) (A : Finset V) (ht : t ∉ A)
    (hinv : ∀ B, Trap S t B → B ⊆ A)
    (hstop : ∀ s ∈ A, ¬ BothEscape S A s) : A = greatestTrap S t := by
  exact RowCrossover.stable_deletion_is_greatest S t A ht hinv hstop

end RowCrossoverSolution
