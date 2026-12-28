import Mathlib

noncomputable section
open scoped BigOperators

namespace HyperplaneHardnessChallenge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- A coordinate always has a distinct competitor. -/
def othersNonempty (i : ι) : (Finset.univ.erase i).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨j, by simp [hj]⟩

/-- Second-smallest score minus smallest score, written without sorting. -/
def gap (z : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i => (Finset.univ.erase i).inf' (othersNonempty i) (fun j => z j - z i))

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Finite suppression. No extended-real entries occur. -/
def suppression : ℝ := (Fintype.card V : ℝ) + 1

def apex (x : V → ℝ) : Option V → ℝ
  | none => 0
  | some i => x i

def unaryData (i : V) : Option V → ℝ
  | none => -1
  | some j => if j = i then 0 else -suppression (V := V)

def setData (S : Finset V) : Option V → ℝ
  | none => 0
  | some j => if j ∈ S then 0 else -suppression (V := V)

def unaryScore (x : V → ℝ) (i : V) : Option V → ℝ :=
  fun j => apex x j - unaryData i j

def setScore (x : V → ℝ) (S : Finset V) : Option V → ℝ :=
  fun j => apex x j - setData S j

def loss (H : Finset (Finset V)) (x : V → ℝ) : ℝ :=
  (∑ i : V, gap (unaryScore x i)) + ∑ S ∈ H, gap (setScore x S)

def Hits (H : Finset (Finset V)) (C : Finset V) : Prop :=
  ∀ S ∈ H, ∃ i ∈ S, i ∈ C

def WellFormed (H : Finset (Finset V)) : Prop := ∀ S ∈ H, S.Nonempty

def binaryPoint (C : Finset V) (i : V) : ℝ := if i ∈ C then 0 else 1

def clip (a : ℝ) : ℝ := min 1 (max 0 a)

def InCube (x : V → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def IsBinary (x : V → ℝ) : Prop := ∀ i, x i = 0 ∨ x i = 1

/-- Empty sets are assigned zero only to make this total; the reduction requires WellFormed. -/
def setMin (S : Finset V) (x : V → ℝ) : ℝ :=
  if h : S.Nonempty then S.inf' h x else 0

def reduced (H : Finset (Finset V)) (x : V → ℝ) : ℝ :=
  (∑ i : V, (1 - x i)) + ∑ S ∈ H, setMin S x


theorem gap_two_smallest (z : ι → ℝ) (i j : ι) (hji : j ≠ i)
    (hij : z i ≤ z j) (hsecond : ∀ k, k ≠ i → z j ≤ z k) :
    gap z = z j - z i := by
  sorry

theorem localization (H : Finset (Finset V)) (x : V → ℝ)
    (hsmall : loss H x ≤ (Fintype.card V : ℝ)) :
    ∀ i, 1 - (Fintype.card V : ℝ) ≤ x i := by
  sorry

theorem reduced_le_loss (H : Finset (Finset V)) (hH : WellFormed H)
    (x : V → ℝ) (hsmall : loss H x ≤ (Fintype.card V : ℝ)) :
    reduced H (fun i => clip (x i)) ≤ loss H x := by
  sorry

theorem cube_loss_eq_reduced (H : Finset (Finset V)) (hH : WellFormed H)
    (x : V → ℝ) (hx : InCube x) : loss H x = reduced H x := by
  sorry

theorem binary_rounding (H : Finset (Finset V)) (x : V → ℝ) (hx : InCube x) :
    ∃ y : V → ℝ, IsBinary y ∧ reduced H y ≤ reduced H x := by
  sorry

theorem repair_binary (H : Finset (Finset V)) (hH : WellFormed H)
    (y : V → ℝ) (hy : IsBinary y) :
    ∃ C : Finset V, Hits H C ∧ (C.card : ℝ) ≤ reduced H y := by
  sorry

theorem extract_hitting_set (H : Finset (Finset V)) (hH : WellFormed H) (x : V → ℝ) :
    ∃ C : Finset V, Hits H C ∧ (C.card : ℝ) ≤ loss H x := by
  sorry

theorem hitting_set_witness (H : Finset (Finset V)) (C : Finset V) (hC : Hits H C) :
    loss H (binaryPoint C) = (C.card : ℝ) := by
  sorry

theorem threshold_equivalence (H : Finset (Finset V)) (hH : WellFormed H) (k : ℝ) :
    (∃ C : Finset V, Hits H C ∧ (C.card : ℝ) ≤ k) ↔
      ∃ x : V → ℝ, loss H x ≤ k := by
  sorry

theorem optimum_equality (H : Finset (Finset V)) (hH : WellFormed H)
    (C : Finset V) (hC : Hits H C)
    (hmin : ∀ D : Finset V, Hits H D → C.card ≤ D.card) :
    loss H (binaryPoint C) = (C.card : ℝ) ∧
      ∀ x : V → ℝ, (C.card : ℝ) ≤ loss H x := by
  sorry

theorem approximation_transfer (H : Finset (Finset V)) (hH : WellFormed H)
    (x : V → ℝ) (α τ : ℝ) (hx : loss H x ≤ α * τ) :
    ∃ C : Finset V, Hits H C ∧ (C.card : ℝ) ≤ α * τ := by
  sorry

theorem identical_row_circuit (a y : Option V → ℝ) (i : Option V) :
    (∑ j ∈ Finset.univ.erase i, a j) + y i =
      (∑ j : Option V, a j) + (y i - a i) := by
  sorry

end HyperplaneHardnessChallenge
