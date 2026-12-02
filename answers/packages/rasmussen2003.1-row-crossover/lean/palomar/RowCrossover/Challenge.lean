import Mathlib

open scoped BigOperators

namespace RowCrossoverChallenge

abbrev RowTable (R : Type) (J : R → Type) := (r : R) → J r → ℝ
abbrev ScalarMask (R : Type) (J : R → Type) := (r : R) → J r → Bool

/-- A sampled uniform row choice followed by copying each complete row. -/
def liftRowMask {R : Type} {J : R → Type} (choose : R → Bool) : ScalarMask R J :=
  fun r _ => choose r

/-- A row mask with the selected parent alternating across sampled cut boundaries. -/
def intervalMask (first : Bool) (cuts : Finset ℕ) (row : ℕ) : Bool :=
  if (cuts.filter (fun cut => cut ≤ row)).card % 2 = 0 then first else !first

def RowConstant {R : Type} {J : R → Type} (m : ScalarMask R J) : Prop :=
  ∀ r j k, m r j = m r k

def complement {R : Type} {J : R → Type} (m : ScalarMask R J) : ScalarMask R J :=
  fun r j => !(m r j)

def breed {R : Type} {J : R → Type} (m : ScalarMask R J)
    (x y : RowTable R J) : RowTable R J :=
  fun r j => cond (m r j) (y r j) (x r j)

noncomputable def rowMass {R : Type} {J : R → Type} [∀ r, Fintype (J r)]
    (x : RowTable R J) (r : R) : ℝ :=
  ∑ j, x r j

def RawValid {R : Type} {J : R → Type} [∀ r, Fintype (J r)] (x : RowTable R J) : Prop :=
  (∀ r j, 0 ≤ x r j) ∧ ∀ r, 0 < rowMass x r

def Stochastic {R : Type} {J : R → Type} [∀ r, Fintype (J r)] (x : RowTable R J) : Prop :=
  (∀ r j, 0 ≤ x r j) ∧ ∀ r, rowMass x r = 1

noncomputable def normalize {R : Type} {J : R → Type} [∀ r, Fintype (J r)]
    (x : RowTable R J) : RowTable R J :=
  fun r j => x r j / rowMass x r

def WithinBox {R : Type} {J : R → Type} (lo hi x : RowTable R J) : Prop :=
  ∀ r j, lo r j ≤ x r j ∧ x r j ≤ hi r j

abbrev Supports (V : Type) := Bool → V → Finset V

def selectedSupport {V : Type} (S : Supports V) (m : V → Bool) (s : V) : Finset V :=
  S (m s) s

def arc {V : Type} (S : V → Finset V) (t s u : V) : Prop :=
  s ≠ t ∧ u ∈ S s

def unionArc {V : Type} (S : Supports V) (t s u : V) : Prop :=
  arc (S false) t s u ∨ arc (S true) t s u

/-- The support-graph criterion for almost-sure termination in a finite chain. -/
def EndsFrom {V : Type} (S : V → Finset V) (t b : V) : Prop :=
  ∀ s, Relation.ReflTransGen (arc S t) b s → Relation.ReflTransGen (arc S t) s t

def Trap {V : Type} (S : Supports V) (t : V) (A : Finset V) : Prop :=
  t ∉ A ∧ ∀ s ∈ A, ∃ parent, S parent s ⊆ A

noncomputable def greatestTrap {V : Type} [Fintype V] (S : Supports V) (t : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun s => ∃ A, Trap S t A ∧ s ∈ A)

def BothEscape {V : Type} (S : Supports V) (A : Finset V) (s : V) : Prop :=
  ∀ parent, ∃ u ∈ S parent s, u ∉ A

/-- Theorem 1: the masks respecting every probability row are exactly the row masks. -/
theorem row_mask_characterization {R : Type} {J : R → Type} [∀ r, Fintype (J r)]
    (hne : ∀ r, Nonempty (J r)) (m : ScalarMask R J) :
    (RowConstant m ↔ ∀ x y, RawValid x → RawValid y →
      RawValid (breed m x y) ∧ normalize (breed m x y) = breed m (normalize x) (normalize y)) ∧
    (RowConstant m ↔ ∀ x y, Stochastic x → Stochastic y → Stochastic (breed m x y)) := by
  sorry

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
  sorry

/-- Theorem 2: failing absorption is witnessed by a fixed mask reaching the greatest trap. -/
theorem all_masks_end_iff_no_reachable_trap {V : Type} [Fintype V]
    (S : Supports V) (t b : V) (hrows : ∀ p s, s ≠ t → (S p s).Nonempty) :
    (∀ m, EndsFrom (selectedSupport S m) t b) ↔
      ∀ s ∈ greatestTrap S t, ¬ Relation.ReflTransGen (unionArc S t) b s := by
  sorry

/-- Theorem 2: a deletion step cannot remove a vertex of any trap. -/
theorem deletion_preserves_traps {V : Type} [DecidableEq V] (S : Supports V)
    (t s : V) (A B : Finset V) (htrap : Trap S t B) (hsub : B ⊆ A)
    (hesc : BothEscape S A s) : B ⊆ A.erase s := by
  sorry

/-- Theorem 2: a terminal deletion set containing all traps is the greatest trap. -/
theorem stable_deletion_is_greatest {V : Type} [Fintype V] (S : Supports V)
    (t : V) (A : Finset V) (ht : t ∉ A)
    (hinv : ∀ B, Trap S t B → B ⊆ A)
    (hstop : ∀ s ∈ A, ¬ BothEscape S A s) : A = greatestTrap S t := by
  sorry

end RowCrossoverChallenge
