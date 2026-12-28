module

public import FixedLeafSymmetry.Ports

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry

open Finset FixedLeafSymmetry.Proof
open scoped Classical

noncomputable section

variable {n r : ℕ}

lemma mass_symmetric (G : Net n) (hs : G.Simple) (hm : G.Symmetric) : G.mass ≤ 1/2 := by
  have hne : G.order ≠ 1 := by
    intro h
    have sub := (Nat.card_eq_one_iff_unique.mp h).1
    obtain ⟨σ,x,hx⟩ := hm
    exact hx (congrArg (fun e : G.Iso G => e.f x) (sub.elim σ (.refl G)))
  have ht : 2 ≤ (G.order : ℝ) := by
    have := G.order_pos
    exact_mod_cast (show 2 ≤ G.order by omega)
  rw [Net.mass, ite_eq_left hs]
  exact one_div_le_one_div_of_le (by norm_num) ht

lemma weight_ceiling (n r : ℕ) :
    2 * weight n r ≤ (simple n r : ℝ) + rigid n r := by
  have h (x : Tier n r) :
      2 * x.rep.mass ≤ (if x.rep.Simple then (1 : ℝ) else 0) +
        (if x.rep.Simple ∧ ¬x.rep.Symmetric then 1 else 0) := by
    by_cases hs : x.rep.Simple
    · by_cases hm : x.rep.Symmetric
      · simpa [hs,hm] using (show 2*x.rep.mass ≤ 1 by
          linarith only [mass_symmetric x.rep hs hm])
      simp [hs,hm,Net.mass,Net.order_rigid hm]
      norm_num
    simp [Net.mass,hs]
  simpa only [weight_eq,simple_eq,rigid_eq,sum_add_distrib,← mul_sum,sum_boole] using
    sum_le_sum (s := univ) (fun x _ => h x)

lemma positive_part (n r : ℕ) (hw : 0 < weight n r)
    (half : (simple n r : ℝ) ≤ 2 * weight n r) :
    bias n r = rigid n r * (1 / weight n r - 1 / (simple n r : ℝ)) := by
  have ht := hw.trans_le (weight_le n r)
  have h (x : Tier n r) :
      max (x.rep.mass / weight n r -
        (if x.rep.Simple then (1:ℝ) / simple n r else 0)) 0 =
        (if x.rep.Simple ∧ ¬x.rep.Symmetric then 1 else 0) *
          (1 / weight n r - 1 / (simple n r : ℝ)) := by
    by_cases hs : x.rep.Simple
    · rw [ite_eq_left hs]
      by_cases hm : x.rep.Symmetric
      · have hm' : x.rep.mass / weight n r ≤ 1 / (simple n r : ℝ) := by
          rw [div_le_div_iff₀ hw ht]
          linarith only [half,mul_le_mul_of_nonneg_right (mass_symmetric x.rep hs hm) ht.le]
        rw [max_eq_right (sub_nonpos.mpr hm')]
        simp [hm]
      rw [Net.mass,ite_eq_left hs,Net.order_rigid hm]
      simp only [hs,hm,not_false_eq_true,and_self,ite_true,Nat.cast_one,div_one,one_mul]
      exact max_eq_left (sub_nonneg.mpr (one_div_le_one_div_of_le hw (weight_le n r)))
    simp [hs,Net.mass]
  rw [bias, finsum_eq_sum_of_fintype]
  simp_rw [h]
  rw [← sum_mul,sum_boole,rigid_eq]

/-- The probability discrepancy is concentrated on the rigid classes. `thm:bias` -/
theorem Proof.sampling_bias (n r : ℕ) (hw : 0 < weight n r)
    (hp : probability n r ≤ 1/2) :
    bias n r = rigid n r * (1 / weight n r - 1 / (simple n r : ℝ)) ∧
      probability n r / 3 ≤ bias n r ∧ bias n r ≤ probability n r := by
  have ht := hw.trans_le (weight_le n r)
  have split := congrArg (Nat.cast : ℕ → ℝ) (partition n r)
  push_cast at split
  rw [probability, div_le_iff₀ ht] at hp
  have ha : (simple n r : ℝ) ≤ 2 * rigid n r := by linarith
  have hc := weight_ceiling n r
  have half : (simple n r : ℝ) ≤ 2 * weight n r := by linarith [rigid_weight n r]
  refine ⟨positive_part n r hw half, ?_⟩
  rw [positive_part n r hw half,probability]
  have hs : 0 ≤ (symmetric n r : ℝ) := by positivity
  have hle : weight n r ≤ 3 / 2 * rigid n r := by linarith
  constructor
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hle hs,
      mul_le_mul_of_nonneg_left (show (symmetric n r : ℝ) ≤
        2*((simple n r : ℝ)-weight n r) by linarith)
        (show 0 ≤ (rigid n r : ℝ) by positivity)]
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left (rigid_weight n r) ht.le,
      congrArg (fun a : ℝ => a * weight n r) split]

/-- Sharp rate of total variation on large simple tiers. `cor:bias` -/
theorem Proof.bias_rate :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → 2 ≤ r → k ≤ n+r →
      c * r * (r-1 : ℝ) ≤ ((n : ℝ)+r)^3 * bias n r ∧
      ((n : ℝ)+r)^3 * bias n r ≤ B * r * (r-1 : ℝ) := by
  obtain ⟨c,B,hc,hB,k,h⟩ := sharp_rate
  obtain ⟨m,hm⟩ := exists_nat_gt (2*B)
  refine ⟨c/3,B,by positivity,hB,k+m,?_⟩
  intro n r hn hr hkm
  have ht : 2*B < (n:ℝ)+r :=
    hm.trans_le (by exact_mod_cast (show m ≤ n+r by omega))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < ((n:ℝ)+r)^3 := by positivity
  obtain ⟨lo,hi⟩ := h n r hn (by omega)
  have hh : probability n r ≤ 1/2 := by
    have sq : (r:ℝ)*(r-1) ≤ ((n:ℝ)+r)^2 := by
      nlinarith [show 0 ≤ (n:ℝ)*r by positivity,show 0 ≤ (r:ℝ) by positivity]
    apply le_of_mul_le_mul_left _ hp
    linarith only [hi,mul_le_mul_of_nonneg_left sq hB.le,
      mul_le_mul_of_nonneg_right ht.le (sq_nonneg ((n:ℝ)+r))]
  obtain ⟨_,left,right⟩ := sampling_bias n r (weight_pos hn hr) hh
  exact ⟨by linarith only [lo,mul_le_mul_of_nonneg_left left hp.le],
    (mul_le_mul_of_nonneg_left right hp.le).trans hi⟩

/-- Uniformly sampled multigraphs use vertex symmetries, ignoring exchanges
of parallel copies of an arc. `cor:multi` -/
theorem Proof.multigraph_rate :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → 2 ≤ r → k ≤ n+r →
      c * r * (r-1 : ℝ) ≤ ((n : ℝ)+r)^3 * ((moved n r : ℝ) / total n r) ∧
      ((n : ℝ)+r)^3 * ((moved n r : ℝ) / total n r) ≤ B * r * (r-1 : ℝ) := by
  obtain ⟨D,hd,i,hi⟩ := rigid_comparison
  obtain ⟨c,hc,j,hj⟩ := uniform_lower
  obtain ⟨B,hB,k,hk⟩ := uniform_moved
  refine ⟨c/D,B,by positivity,hB,i+j+k,?_⟩
  intro n r hn hr h
  have hp : 0 < (simple n r : ℝ) := by exact_mod_cast denominator_pos hn hr
  have hs : (simple n r : ℝ) ≤ total n r := by exact_mod_cast simple_total n r
  have ht := hp.trans_le hs
  have hit : (total n r : ℝ) ≤ D * simple n r :=
    (hi n r hn (by omega)).trans (mul_le_mul_of_nonneg_left
      ((rigid_weight n r).trans (weight_le n r)) hd.le)
  have hr' : 0 ≤ (r:ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ r by omega))
  rw [← mul_div_assoc]
  constructor
  · have hl := hj n r hn (by omega)
    rw [probability, ← mul_div_assoc, le_div_iff₀ hp] at hl
    rw [le_div_iff₀ ht]
    calc
      _ ≤ c/D*r*(r-1:ℝ)*(D * simple n r) := mul_le_mul_of_nonneg_left hit (by positivity)
      _ = c*r*(r-1:ℝ)*simple n r := by field_simp
      _ ≤ _ := hl.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (symmetric_le n r))
        (by positivity))
  · rw [div_le_iff₀ ht]
    exact (hk n r hn (by omega)).trans
      (mul_le_mul_of_nonneg_left ((weight_le n r).trans hs) (by positivity))

end

end FixedLeafSymmetry
