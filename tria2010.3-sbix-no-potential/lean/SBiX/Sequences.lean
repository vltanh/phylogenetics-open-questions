import SBiX.Scaling
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

-- BEGIN SEQUENCE DEFINITIONS
namespace SBiX

/-- An exact binary alignment producing the obstruction. -/
def sequences : Fin 6 → List Bool :=
  ![[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
    [false, false, true, false, false, false, true, false, false, false, false, false, true, true, true, false, true, true, true, true, true, false, false, false, false, false],
    [false, false, false, true, true, true, false, true, true, true, true, false, false, false, false, true, false, true, true, true, true, false, true, true, true, true],
    [true, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true],
    [false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true],
    [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true]]

/-- Number of mismatching aligned sites. All sequences below have equal length. -/
def hamming : List Bool → List Bool → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: x, b :: y => (if a = b then 0 else 1) + hamming x y

def sequenceDistance (i j : Fin 6) : ℚ :=
  (hamming (sequences i) (sequences j) : ℚ) / 26

/-- Append invariant sites; pairwise mismatch counts are unchanged. -/
def padded (m : ℕ) (i : Fin 6) : List Bool := sequences i ++ List.replicate m false

def paddedDistance (m : ℕ) (i j : Fin 6) : ℚ :=
  (hamming (padded m i) (padded m j) : ℚ) / ((26 + m : ℕ) : ℚ)

end SBiX
-- END SEQUENCE DEFINITIONS

namespace SBiX

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem sequence_lengths : ∀ i, (sequences i).length = 26 := by decide

theorem hamming_matrix : ∀ i j,
    (hamming (sequences i) (sequences j) : ℚ) = 2 * witness i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [sequences, hamming, witness]

theorem normalized_matrix : sequenceDistance = scaled witness (1 / 13) := by
  funext i j
  unfold sequenceDistance scaled
  rw [hamming_matrix]
  ring

/-- A concrete binary alignment realizes the strict-metric obstruction. -/
theorem hamming_counterexample {β : Type*} [Preorder β] :
    (∀ i, (sequences i).length = 26) ∧ StrictMetric sequenceDistance ∧
      ¬ ∃ F : ETree (Fin 6) → β, DecreasingPotential sequenceDistance 5 F := by
  refine ⟨sequence_lengths, ?_⟩
  rw [normalized_matrix]
  exact no_potential_scaled (1 / 13) (by norm_num)

theorem hamming_self (x : List Bool) : hamming x x = 0 := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [hamming, ih]

theorem hamming_append_same (x y z : List Bool) (h : x.length = y.length) :
    hamming (x ++ z) (y ++ z) = hamming x y := by
  induction x generalizing y with
  | nil =>
    have hy : y = [] := List.length_eq_zero_iff.mp h.symm
    subst y
    simp [hamming, hamming_self]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      have hxy : x.length = y.length := Nat.succ.inj h
      simp only [List.cons_append, hamming, ih y hxy]

theorem padded_lengths (m : ℕ) : ∀ i, (padded m i).length = 26 + m := by
  intro i
  simp only [padded, List.length_append, List.length_replicate, sequence_lengths]

theorem padded_matrix (m : ℕ) : paddedDistance m = scaled witness (2 / (26 + m)) := by
  funext i j
  unfold paddedDistance padded scaled
  rw [hamming_append_same _ _ _ ((sequence_lengths i).trans (sequence_lengths j).symm),
      hamming_matrix]
  simp only [Nat.cast_add, Nat.cast_ofNat, div_mul_eq_mul_div]

/-- The same obstruction is realized by binary alignments of every length at least 26. -/
theorem padded_hamming_counterexample {β : Type*} [Preorder β] (m : ℕ) :
    (∀ i, (padded m i).length = 26 + m) ∧ StrictMetric (paddedDistance m) ∧
      ¬ ∃ F : ETree (Fin 6) → β, DecreasingPotential (paddedDistance m) 5 F := by
  refine ⟨padded_lengths m, ?_⟩
  rw [padded_matrix]
  apply no_potential_scaled
  exact div_pos (by decide) (add_pos_of_pos_of_nonneg (by decide) (Nat.cast_nonneg m))

end SBiX
