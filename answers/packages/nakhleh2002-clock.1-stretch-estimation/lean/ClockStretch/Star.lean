import ClockStretch.Defs

open scoped BigOperators
open ClockStretch Finset

namespace ClockStretchSolution

private noncomputable def contrast (a b : Fin 4) : ℝ := if a = b then 3 / 4 else -1 / 4

private theorem contrast_sum (b : Fin 4) : ∑ a, contrast a b = 0 := by
  fin_cases b <;> norm_num [contrast,Fin.sum_univ_succ]

private theorem entry_decomp (a b : Fin 4) (r : ℝ) : jcEntry r a b = contrast a b * r + 1/4 := by
  unfold jcEntry contrast
  split <;> ring

private noncomputable def complementFactor {L : Type*} [Fintype L] [DecidableEq L] (s : Finset L) : ℝ :=
  ∏ _ ∈ (univ : Finset L) \ s, (1 / 4 : ℝ)

private noncomputable def contrastProduct {L : Type*} (obs : L → Fin 4) (s : Finset L) (root : Fin 4) : ℝ :=
  ∏ x ∈ s, contrast root (obs x)

private noncomputable def starCoeff {L : Type*} [Fintype L] [DecidableEq L]
    (obs : L → Fin 4) (s : Finset L) : ℝ :=
  (1 / 4 : ℝ) * (∑ root : Fin 4, contrastProduct obs s root) * complementFactor s

private theorem starCoeff_single {L : Type*} [Fintype L] [DecidableEq L]
    (obs : L → Fin 4) (x : L) : starCoeff obs {x} = 0 := by
  simp only [starCoeff,contrastProduct,prod_singleton,contrast_sum,mul_zero,zero_mul]

private theorem conditional_prod {L : Type*} [Fintype L] [DecidableEq L]
    (p : L → ℝ) (obs : L → Fin 4) (a : ℝ) (root : Fin 4) :
    (∏ x, jcEntry (Real.exp (-a * p x)) root (obs x)) =
      ∑ s ∈ (univ : Finset L).powerset,
        contrastProduct obs s root * complementFactor s * Real.exp (-a * ∑ x ∈ s, p x) := by
  simp_rw [entry_decomp,prod_add]
  apply sum_congr rfl
  intro s _
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
  unfold contrastProduct complementFactor
  ring

private theorem conditional_law {L : Type*} [Fintype L] [DecidableEq L]
    (p : L → ℝ) (obs : L → Fin 4) (a : ℝ) :
    (∑ root : Fin 4, (1/4 : ℝ) * ∏ x, jcEntry (Real.exp (-a * p x)) root (obs x)) =
      ∑ s ∈ (univ : Finset L).powerset, starCoeff obs s * Real.exp (-a * ∑ x ∈ s, p x) := by
  simp_rw [conditional_prod,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  unfold starCoeff
  rw [mul_sum, sum_mul, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

private theorem star_expansion {L : Type*} [Fintype L] [DecidableEq L] {m : ℕ}
    (first step : ℝ) (p : L → ℝ) (w : Fin m → ℝ) (obs : L → Fin 4) :
    jcStarLaw w first step p obs =
      ∑ s ∈ (univ : Finset L).powerset, starCoeff obs s * moment w first step (∑ x ∈ s, p x) := by
  unfold jcStarLaw moment
  simp_rw [conditional_law,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  exact sum_congr rfl fun _ _ => by ring

/-- A JC star law depends on its rate mass and the moments of pendant sums of size at least two. -/
theorem jc_star_matching_law {L : Type*} [Fintype L] [DecidableEq L] {m : ℕ}
    (first step : ℝ) (p q : L → ℝ) (w z : Fin m → ℝ)
    (unit_w : ∑ i, w i = 1) (unit_z : ∑ i, z i = 1)
    (equal : ∀ S : Finset L, 2 ≤ S.card →
      moment w first step (∑ x ∈ S, p x) = moment z first step (∑ x ∈ S, q x)) :
    ∀ obs, jcStarLaw w first step p obs = jcStarLaw z first step q obs := by
  intro obs
  rw [star_expansion,star_expansion]
  apply sum_congr rfl
  intro s _
  by_cases h : 2 ≤ s.card
  · rw [equal s h]
  by_cases zc : s.card = 0
  · rw [card_eq_zero.mp zc]
    simp [moment,unit_w,unit_z]
  · have one : s.card = 1 := by omega
    obtain ⟨x,rfl⟩ := card_eq_one.mp one
    simp [starCoeff_single]

end ClockStretchSolution
