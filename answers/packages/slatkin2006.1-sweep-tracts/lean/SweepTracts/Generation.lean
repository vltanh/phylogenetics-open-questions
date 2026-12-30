module

public import SweepTracts.Merit

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable (n : ℕ) (w : ℝ) (hn : 0 < n) (hw : 1 < w)

include hn hw in
theorem generation_nonneg (t i : ℕ) : 0 ≤ generation n w t i := by
  induction t generalizing i with
  | zero => rw [generation]; split <;> norm_num
  | succ t ih =>
    rw [generation]
    refine Finset.sum_nonneg fun k hk => mul_nonneg (ih _) ?_
    obtain ⟨h₁,h₂⟩ := share_range n w k hn hw (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    exact offspring_nonneg n _ h₁ h₂ _

include hn in
theorem generation_total (t : ℕ) :
    ∑ i ∈ Finset.range (n+1), generation n w t i = 1 := by
  induction t with
  | zero => simp [generation,hn]
  | succ t ih =>
    simp only [generation,offspringLaw]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,offspring_sum,ih]

include hn in
theorem initial_count (f : ℕ → ℝ) : countMean n w 0 f = f 1 := by
  simp [countMean,generation,ite_mul,hn]

theorem count_step (t : ℕ) (f : ℕ → ℝ) :
    countMean n w (t+1) f =
    countMean n w t (fun k => ∑ i ∈ Finset.range (n+1), offspringLaw n w k i * f i) := by
  simp only [countMean,generation,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

include hn hw in
/-- `lem:counts` Finite-time extinction probability. -/
theorem zero_bound (t : ℕ) : generation n w t 0 ≤ 1/w := by
  let f := fun i : ℕ => (1/w)^i
  have h (s) : countMean n w s f ≤ 1/w := by
    induction s with
    | zero => rw [initial_count n w hn]; simp [f]
    | succ s ih =>
      rw [count_step]
      exact le_trans (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (fitness_moment n w k hn hw (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
        (generation_nonneg n w hn hw s k)) ih
  have hw' : 0 < w := by linarith
  have h₀ : 0 ≤ 1/w := by positivity
  refine le_trans ?_ (h t)
  have he := Finset.single_le_sum (f := fun i => generation n w t i * f i)
    (fun i _ => mul_nonneg (generation_nonneg n w hn hw t i) (pow_nonneg h₀ _))
    (show 0 ∈ Finset.range (n+1) by simp)
  simpa [countMean,f] using he

include hn hw in
theorem endpoint_mass (t : ℕ) (j : ℕ) (hj : j = 0 ∨ j = n) :
    generation n w t j ≤ generation n w (t+1) j := by
  have h : offspringLaw n w j j = 1 := by
    unfold offspringLaw
    rcases hj with rfl | h'
    · rw [(share_absorb n w hn hw).1, (offspring_endpoints n 0 (by omega)).1,ite_eq_left rfl]
    · rw [h',(share_absorb n w hn hw).2, (offspring_endpoints n n le_rfl).2,ite_eq_left rfl]
  rw [generation]
  have hp (i) (hi : i ∈ Finset.range (n+1)) :
      0 ≤ generation n w t i * offspringLaw n w i j := by
    obtain ⟨h₁,h₂⟩ := share_range n w i hn hw (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    exact mul_nonneg (generation_nonneg n w hn hw t i) (offspring_nonneg n _ h₁ h₂ _)
  simpa [h] using Finset.single_le_sum hp (show j ∈ Finset.range (n+1) by
    rw [Finset.mem_range]; omega)

include hn hw in
theorem interior_drop (t : ℕ) : interior n w (t+1) ≤ interior n w t := by
  unfold interior
  exact sub_le_sub (sub_le_sub_left (endpoint_mass n w hn hw t 0 (.inl rfl)) _)
    (endpoint_mass n w hn hw t n (.inr rfl))

include hn hw in
private theorem endpoint_mean (f : ℕ → ℝ) (j : ℕ) (hj : j = 0 ∨ j = n) :
    (∑ i ∈ Finset.range (n+1), offspringLaw n w j i * f i) = f j := by
  have he (i) (hi : i ∈ Finset.range (n+1)) :
      offspringLaw n w j i = if i = j then 1 else 0 := by
    unfold offspringLaw
    rcases hj with rfl | h'
    · rw [(share_absorb n w hn hw).1]
      exact (offspring_endpoints n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
    · rw [h',(share_absorb n w hn hw).2]
      exact (offspring_endpoints n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2
  refine Eq.trans (Finset.sum_congr rfl (fun i hi => congrArg (· * f i) (he i hi))) ?_
  have hm : j ∈ Finset.range (n+1) := by rw [Finset.mem_range]; omega
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',ite_eq_left hm]

variable (K : ℝ) (hk₀ : 0 < K) (hk₁ : w+1 < (w-1)*K) (hn' : 2*K ≤ n)

include hn hw hk₀ hk₁ hn' in
theorem merit_step (t : ℕ) :
    countMean n w t (merit n w K) + driftGap w K * interior n w t ≤
    countMean n w (t+1) (merit n w K) := by
  let f (k : ℕ) : ℝ := merit n w K k + driftGap w K *
    (1 - (if k = 0 then 1 else 0) - (if k = n then 1 else 0))
  have hh : countMean n w t f =
      countMean n w t (merit n w K) + driftGap w K * interior n w t := by
    simp only [countMean,f,mul_add,Finset.sum_add_distrib]
    congr 1
    simp_rw [mul_left_comm (generation n w t _) (driftGap w K),← Finset.mul_sum]
    simp [interior,mul_sub,Finset.sum_sub_distrib,mul_ite,generation_total n w hn]
  rw [← hh,count_step]
  refine Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_left ?_ (generation_nonneg n w hn hw t k)
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  by_cases he : k = 0 ∨ k = n
  · dsimp only
    rw [endpoint_mean n w hn hw (merit n w K) k he]
    rcases he with rfl | rfl <;> simp [f,hn.ne',Ne.symm hn.ne']
  · simp only [not_or] at he
    simpa [f,he.1,he.2] using merit_increase n w k hw K hk₀ hk₁
      (Nat.pos_of_ne_zero he.1) (lt_of_le_of_ne hk' he.2) hn'

end SweepTracts
