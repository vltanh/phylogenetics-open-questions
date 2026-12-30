module

public import MixedTopology.Posterior

@[expose] public noncomputable section

namespace MixedTopology.Proof
open Finset

open Filter Topology

variable {I : Type*} [Fintype I] (a b : I → ℝ)

theorem strict_affinity (ha : ∑ i, (a i)^2 = (1:ℝ)) (hb : ∑ i, (b i)^2 = (1:ℝ))
    (hne : a ≠ b) : affinity a b < 1 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have h : ∑ i, 2*(a i*b i) < ∑ i, ((a i)^2+(b i)^2) := by
    apply sum_lt_sum
    · intro i _
      nlinarith [sq_nonneg (a i-b i)]
    · refine ⟨j, mem_univ j, ?_⟩
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hj)]
  rw [← mul_sum,sum_add_distrib,ha,hb] at h
  unfold affinity
  linarith

theorem affinity_pow (s : ℕ) :
    ∑ x : Fin s → I, iid a x * iid b x = affinity a b ^ s := by
  simp only [iid, ← prod_mul_distrib]
  exact iid_total (fun i => a i*b i) s

theorem risk_bound (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (u v : ℝ)
    (hu : 0 < u) (hv : 0 ≤ v) (s : ℕ) :
    competitor a b u v s ≤ (v / u) * affinity a b ^ s := by
  unfold competitor
  rw [← affinity_pow,mul_sum]
  refine sum_le_sum ?_
  intro x _
  have hx : 0 ≤ iid a x := prod_nonneg fun i _ => ha _
  have hy : 0 ≤ iid b x := prod_nonneg fun i _ => hb _
  split
  · rename_i e
    rw [div_mul_eq_mul_div, le_div_iff₀ hu]
    nlinarith [mul_le_mul_of_nonneg_right e hx]
  · positivity

theorem risk_limit (ha : Law (fun i => (a i)^2)) (hb : Law (fun i => (b i)^2))
    (h1 : ∀ i, 0 ≤ a i) (h2 : ∀ i, 0 ≤ b i) (hne : a ≠ b) (u v : ℝ)
    (hu : 0 < u) (hv : 0 ≤ v) :
    Tendsto (competitor a b u v) atTop (𝓝 0) := by
  have haff : 0 ≤ affinity a b := sum_nonneg fun i _ => mul_nonneg (h1 i) (h2 i)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one haff
    (strict_affinity a b ha.2 hb.2 hne)).const_mul (v/u)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun s => ?_) (risk_bound a b h1 h2 u v hu hv)
  unfold competitor
  apply sum_nonneg
  intro i _
  split
  · exact sq_nonneg _
  · exact le_rfl

end MixedTopology.Proof
