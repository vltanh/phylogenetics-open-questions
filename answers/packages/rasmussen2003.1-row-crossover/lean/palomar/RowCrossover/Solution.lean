module
public import RowCrossover.Results

public section

namespace RowCrossoverChallenge
open RowCrossover

theorem row_mask_characterization {R : Type} {J : R → Type} [∀ r, Fintype (J r)]
    (hne : ∀ r, Nonempty (J r)) (m : ScalarMask R J) :
    (RowConstant m ↔ ∀ x y, RawValid x → RawValid y →
      RawValid (breed m x y) ∧ normalize (breed m x y) = breed m (normalize x) (normalize y)) ∧
    (RowConstant m ↔ ∀ x y, Stochastic x → Stochastic y → Stochastic (breed m x y)) := by
  exact RowCrossover.row_mask_characterization hne m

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

theorem reachable_trap_has_counterexample {V : Type} [Fintype V]
    (S : Supports V) (t b s : V) (hs : s ∈ greatestTrap S t)
    (h : Relation.ReflTransGen (unionArc S t) b s) :
    ∃ (m : V → Bool) (z : V), z ∈ greatestTrap S t ∧
      Relation.ReflTransGen (arc (selectedSupport S m) t) b z ∧
      ¬ Relation.ReflTransGen (arc (selectedSupport S m) t) z t := by
  exact RowCrossover.reachable_trap_has_counterexample S t b s hs h

theorem all_masks_end_iff_no_reachable_trap {V : Type} [Fintype V]
    (S : Supports V) (t b : V) (_hrows : ∀ p s, s ≠ t → (S p s).Nonempty) :
    (∀ m, EndsFrom (selectedSupport S m) t b) ↔
      ∀ s ∈ greatestTrap S t, ¬ Relation.ReflTransGen (unionArc S t) b s := by
  exact RowCrossover.all_masks_end_iff_no_reachable_trap S t b _hrows

theorem deletion_preserves_traps {V : Type} [DecidableEq V] (S : Supports V)
    (t s : V) (A B : Finset V) (htrap : Trap S t B) (hsub : B ⊆ A)
    (hesc : BothEscape S A s) : B ⊆ A.erase s := by
  exact RowCrossover.deletion_preserves_traps S t s A B htrap hsub hesc

theorem stable_deletion_is_greatest {V : Type} [Fintype V] (S : Supports V)
    (t : V) (A : Finset V) (ht : t ∉ A)
    (hinv : ∀ B, Trap S t B → B ⊆ A)
    (hstop : ∀ s ∈ A, ¬ BothEscape S A s) : A = greatestTrap S t := by
  exact RowCrossover.stable_deletion_is_greatest S t A ht hinv hstop

end RowCrossoverChallenge
