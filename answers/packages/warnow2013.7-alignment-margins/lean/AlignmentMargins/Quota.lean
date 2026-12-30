module
public import AlignmentMargins.Product

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

lemma round_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun m : ℕ => (⌊(m:ℝ)*x⌋₊:ℝ) / m) atTop (nhds x) := by
  have lo := (tendsto_const_nhds (x := x)).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0:ℝ) < m := by positivity
    rw [le_div_iff₀ hm',sub_mul,div_mul_cancel₀ _ hm'.ne']
    linarith [Nat.lt_floor_add_one ((m:ℝ)*x)]
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m),mul_comm x]
  exact Nat.floor_le (by positivity)

variable {I : Type*} [Fintype I] [DecidableEq I] [Inhabited I]

noncomputable def quota (w : I → ℝ) (ν : ℝ) (m : ℕ) (i : I) : ℕ :=
  ⌊(m:ℝ)*(ν*w i)⌋₊ +
    if i = default then ⌊(m:ℝ)*ν⌋₊ - ∑ j, ⌊(m:ℝ)*(ν*w j)⌋₊ else 0

omit [DecidableEq I] [Inhabited I] in
lemma floor_sum_le {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {ν : ℝ} (hν : 0 ≤ ν) (m : ℕ) :
    (∑ i, ⌊(m:ℝ)*(ν*w i)⌋₊) ≤ ⌊(m:ℝ)*ν⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_sum]
  have h := sum_le_sum (s := univ) (fun i _ =>
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (mul_nonneg hν (hw i))))
  simpa only [← mul_sum,h1,mul_one] using h

lemma quota_sum {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {ν : ℝ} (hν : 0 ≤ ν) (m : ℕ) :
    (∑ i, quota w ν m i) = ⌊(m:ℝ)*ν⌋₊ := by
  unfold quota
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
  exact Nat.add_sub_of_le (floor_sum_le hw h1 hν m)

lemma quota_limit {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {ν : ℝ} (hν : 0 ≤ ν) (i : I) :
    Tendsto (fun m : ℕ => (quota w ν m i:ℝ) / m) atTop (nhds (ν*w i)) := by
  have hl (j : I) := round_limit (mul_nonneg hν (hw j))
  by_cases he : i = default
  · have hs := tendsto_finsetSum univ (fun j _ => hl j)
    rw [← mul_sum,h1,mul_one] at hs
    have ht := (hl i).add ((round_limit hν).sub hs)
    rw [sub_self,add_zero] at ht
    simpa only [quota,he,ite_true,Nat.cast_add,Nat.cast_sub (floor_sum_le hw h1 hν _),
      Nat.cast_sum, add_div,sub_div,sum_div] using ht
  simpa only [quota,he,ite_false,add_zero] using hl i

lemma quota_score {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {ν : ℝ} (hν : 0 ≤ ν) (v : I → ℝ) :
    Tendsto (fun m : ℕ => (∑ i, (quota w ν m i:ℝ)*v i) / (2*m:ℕ))
      atTop (nhds (ν/2*∑ i, w i*v i)) := by
  have hl := (tendsto_finsetSum univ
    (fun i _ => (quota_limit hw h1 hν i).mul_const (v i))).div_const (2:ℝ)
  have he : (∑ i, ν*w i*v i) / 2 = ν/2*∑ i, w i*v i := by
    simp_rw [mul_assoc]
    rw [← mul_sum]
    ring
  rw [he] at hl
  apply hl.congr'
  filter_upwards with m
  simp only [Nat.cast_mul,Nat.cast_ofNat,sum_div]
  apply sum_congr rfl
  intro i _
  ring

end AlignmentMarginsProof
