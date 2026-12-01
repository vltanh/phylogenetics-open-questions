import StarLS.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace StarLS

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem sqNorm_nonneg (u : ι → ℝ) : 0 ≤ sqNorm u := by
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))

theorem difference_expansion (u v : ι → ℝ) :
    sqNorm (fun i => u i - v i) = sqNorm u - 2*dot u v + sqNorm v := by
  simp only [sqNorm, dot]
  calc
    _ = ∑ i, (u i * u i - 2*(u i*v i) + v i*v i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem dot_combination (r : ι → ℝ) (g : κ → ι → ℝ) (t : κ → ℝ) :
    dot r (combination g t) = ∑ j, t j * dot r (g j) := by
  unfold dot combination
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem one_ray_improves (r v : ι → ℝ) (h : 0 < dot r v) :
    ∃ t : ℝ, 0 < t ∧ sqNorm (fun i => r i - t*v i) < sqNorm r := by
  let q := sqNorm v
  let c := dot r v
  let t := c/(q+1)
  have hq : 0 ≤ q := sqNorm_nonneg v
  have hc : 0 < c := h
  have hden : 0 < q+1 := by linarith
  have ht : 0 < t := div_pos hc hden
  have htc : t*(q+1) = c := by
    dsimp [t]
    exact div_mul_cancel₀ c (ne_of_gt hden)
  refine ⟨t, ht, ?_⟩
  have hd : dot r (fun i => t*v i) = t*c := by
    dsimp [dot, c]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hn : sqNorm (fun i => t*v i) = t^2*q := by
    dsimp [sqNorm, dot, q]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [difference_expansion, hd, hn]
  have htct := congrArg (fun z : ℝ => t*z) htc
  nlinarith [mul_nonneg (sq_nonneg t) hq, sq_pos_of_pos ht]

/-- The nonnegative-span criterion, including all boundary and zero-generator cases. -/
theorem zeroOptimal_iff (r : ι → ℝ) (g : κ → ι → ℝ) :
    ZeroOptimal r g ↔ ∀ j, dot r (g j) ≤ 0 := by
  classical
  constructor
  · intro h j
    by_contra hj
    have hp : 0 < dot r (g j) := lt_of_not_ge hj
    obtain ⟨t, ht, hs⟩ := one_ray_improves r (g j) hp
    have hweights : ∀ k : κ, 0 ≤ (if k = j then t else 0) := by
      intro k
      split_ifs <;> linarith
    have hb := h (fun k => if k = j then t else 0) hweights
    have he : combination g (fun k => if k = j then t else 0) =
        fun i => t*g j i := by
      funext i
      simp [combination, ite_mul]
    rw [he] at hb
    exact (not_lt_of_ge hb) hs
  · intro h t ht
    have hd : dot r (combination g t) ≤ 0 := by
      rw [dot_combination]
      exact Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (ht j) (h j))
    rw [difference_expansion]
    nlinarith [sqNorm_nonneg (combination g t)]

/-- Orthogonal nuisance adjustments cannot change a nonpositive-score certificate. -/
theorem nuisance_certificate (r u : ι → ℝ) (g : κ → ι → ℝ) (t : κ → ℝ)
    (hu : dot r u = 0) (hg : ∀ j, dot r (g j) ≤ 0) (ht : ∀ j, 0 ≤ t j) :
    sqNorm r ≤ sqNorm (fun i => r i - (u i + combination g t i)) := by
  have hd : dot r (combination g t) ≤ 0 := by
    rw [dot_combination]
    exact Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (ht j) (hg j))
  have hdu : dot r (fun i => u i + combination g t i) ≤ 0 := by
    simp only [dot, mul_add, Finset.sum_add_distrib] at *
    linarith
  rw [difference_expansion]
  nlinarith [sqNorm_nonneg (fun i => u i + combination g t i)]

theorem orthogonal_nuisance_iff (r : ι → ℝ) (g : κ → ι → ℝ) :
    (∀ u : ι → ℝ, dot r u = 0 → ∀ t : κ → ℝ, (∀ j, 0 ≤ t j) →
      sqNorm r ≤ sqNorm (fun i => r i - (u i + combination g t i))) ↔
      ∀ j, dot r (g j) ≤ 0 := by
  constructor
  · intro h
    apply (zeroOptimal_iff r g).mp
    intro t ht
    have hzero : dot r (fun _ => 0) = 0 := by simp [dot]
    simpa using h (fun _ => 0) hzero t ht
  · intro h u hu t ht
    exact nuisance_certificate r u g t hu h ht

end StarLS
