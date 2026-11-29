module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators NNReal

namespace GTRAlignment

abbrev State := Fin 4

/-- A positive stationary distribution on the four DNA states. -/
structure Frequencies where
  prob : State → ℝ
  positive : ∀ a, 0 < prob a
  total : ∑ a, prob a = 1

namespace Frequencies

theorem nonneg (π : Frequencies) (a : State) : 0 ≤ π.prob a :=
  (π.positive a).le

theorem le_one (π : Frequencies) (a : State) : π.prob a ≤ 1 := by
  have h := Finset.single_le_sum (fun b (_ : b ∈ Finset.univ) => π.nonneg b)
    (Finset.mem_univ a)
  simpa only [π.total] using h

end Frequencies

/-- The transition laws shared by all edges of a stationary reversible
time-homogeneous Markov model. The common semigroup, rather than separate
positive-semidefinite assumptions on individual edges, is essential. -/
structure ReversibleSemigroup where
  freq : Frequencies
  kernel : ℝ≥0 → State → State → ℝ
  nonneg : ∀ t a b, 0 ≤ kernel t a b
  row_sum : ∀ t a, ∑ b, kernel t a b = 1
  reversible : ∀ t a b, freq.prob a * kernel t a b = freq.prob b * kernel t b a
  zero : ∀ a b, kernel 0 a b = if a = b then 1 else 0
  add : ∀ s t a b, kernel (s + t) a b = ∑ x, kernel s a x * kernel t x b

namespace ReversibleSemigroup

variable (K : ReversibleSemigroup)

theorem kernel_le_one (t : ℝ≥0) (a b : State) : K.kernel t a b ≤ 1 := by
  have h := Finset.single_le_sum
    (fun x (_ : x ∈ Finset.univ) => K.nonneg t a x) (Finset.mem_univ b)
  simpa only [K.row_sum] using h

theorem stationary (t : ℝ≥0) (b : State) :
    ∑ a, K.freq.prob a * K.kernel t a b = K.freq.prob b := by
  calc
    (∑ a, K.freq.prob a * K.kernel t a b) =
        ∑ a, K.freq.prob b * K.kernel t b a :=
      Finset.sum_congr rfl (fun a _ => K.reversible t a b)
    _ = K.freq.prob b := by rw [← Finset.mul_sum, K.row_sum, mul_one]

/-- Pruning two branches gives the transition along their combined path. -/
theorem pair_marginal (s t : ℝ≥0) (a b : State) :
    (∑ x, K.freq.prob x * K.kernel s x a * K.kernel t x b) =
      K.freq.prob a * K.kernel (s + t) a b := by
  calc
    (∑ x, K.freq.prob x * K.kernel s x a * K.kernel t x b) =
        ∑ x, K.freq.prob a * (K.kernel s a x * K.kernel t x b) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [K.reversible s x a]
      ring
    _ = K.freq.prob a * K.kernel (s + t) a b := by
      rw [← Finset.mul_sum, ← K.add]

theorem kernel_pair_sum_le_one (t : ℝ≥0) (a b : State) (hab : a ≠ b) :
    K.kernel t a a + K.kernel t a b ≤ 1 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({a, b} : Finset State) ⊆ Finset.univ from Finset.subset_univ _)
    (fun x (_ : x ∈ Finset.univ) (_ : x ∉ ({a, b} : Finset State)) =>
      K.nonneg t a x)
  simpa only [Finset.sum_pair hab, K.row_sum] using h

/-- A two-state off-diagonal bound derived from the half-time Gram identity.
No spectral or independent-edge positivity assumption is used. -/
theorem pair_bound (t : ℝ≥0) (a b : State) (hab : a ≠ b) :
    K.freq.prob a * K.kernel t a b ≤
      K.freq.prob a * K.freq.prob b / (K.freq.prob a + K.freq.prob b) := by
  have ht : t / 2 + t / 2 = t := by
    apply Subtype.ext
    change (t : ℝ) / 2 + (t : ℝ) / 2 = (t : ℝ)
    ring
  have haa := K.pair_marginal (t / 2) (t / 2) a a
  have hbb := K.pair_marginal (t / 2) (t / 2) b b
  have hab' := K.pair_marginal (t / 2) (t / 2) a b
  rw [ht] at haa hbb hab'
  have hsquare : 0 ≤ ∑ x,
      K.freq.prob x *
        (K.freq.prob b * K.kernel (t / 2) x a -
          K.freq.prob a * K.kernel (t / 2) x b) ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (K.freq.nonneg x) (sq_nonneg _)
  have hexpand :
      (∑ x, K.freq.prob x *
        (K.freq.prob b * K.kernel (t / 2) x a -
          K.freq.prob a * K.kernel (t / 2) x b) ^ 2) =
      K.freq.prob b ^ 2 * (∑ x, K.freq.prob x *
        K.kernel (t / 2) x a * K.kernel (t / 2) x a) +
      K.freq.prob a ^ 2 * (∑ x, K.freq.prob x *
        K.kernel (t / 2) x b * K.kernel (t / 2) x b) -
      (2 * K.freq.prob a * K.freq.prob b) *
        (∑ x, K.freq.prob x * K.kernel (t / 2) x a * K.kernel (t / 2) x b) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hexpand, haa, hbb, hab'] at hsquare
  have ha := mul_le_mul_of_nonneg_left (K.kernel_pair_sum_le_one t a b hab)
    (K.freq.nonneg a)
  have hb := mul_le_mul_of_nonneg_left (K.kernel_pair_sum_le_one t b a hab.symm)
    (K.freq.nonneg b)
  rw [mul_add, mul_one] at ha hb
  rw [K.reversible t b a] at hb
  have ha' := mul_nonneg (sq_nonneg (K.freq.prob b)) (sub_nonneg.mpr ha)
  have hb' := mul_nonneg (sq_nonneg (K.freq.prob a)) (sub_nonneg.mpr hb)
  have hsum : 0 < K.freq.prob a + K.freq.prob b :=
    add_pos (K.freq.positive a) (K.freq.positive b)
  have hscaled :
      (K.freq.prob a * K.kernel t a b * (K.freq.prob a + K.freq.prob b)) *
        (K.freq.prob a + K.freq.prob b) ≤
      (K.freq.prob a * K.freq.prob b) * (K.freq.prob a + K.freq.prob b) := by
    nlinarith [hsquare, ha', hb']
  exact (le_div_iff₀ hsum).2 (le_of_mul_le_mul_right hscaled hsum)

theorem kernel_offdiag_le (t : ℝ≥0) (a b : State) (hab : a ≠ b) :
    K.kernel t a b ≤ K.freq.prob b / (K.freq.prob a + K.freq.prob b) := by
  have hsum : 0 < K.freq.prob a + K.freq.prob b :=
    add_pos (K.freq.positive a) (K.freq.positive b)
  apply (le_div_iff₀ hsum).2
  apply fun h => le_of_mul_le_mul_left h (K.freq.positive a)
  simpa only [mul_assoc] using (le_div_iff₀ hsum).mp (K.pair_bound t a b hab)

end ReversibleSemigroup
end GTRAlignment
