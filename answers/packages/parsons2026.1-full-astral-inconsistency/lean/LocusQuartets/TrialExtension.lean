module

public import LocusQuartets.TrialRows

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Coupling

open Root Rates

theorem guard_same (c s a : ℝ) : guardClock c s a a = a := by unfold guardClock; ring

private theorem assigned (u v x y a b : ℝ) (h : u * x = v * y) :
    u * (x*a + (1-x)*b) = v * (y*a + (1-y)*b) + (u-v)*b := by
  linear_combination (a-b)*h

private theorem remaining (u v x y a b : ℝ) (h : u * (1-x) = v * (1-y)) :
    u * (x*a + (1-x)*b) = v * (y*a + (1-y)*b) + (u-v)*a := by
  linear_combination (b-a)*h

variable (p : Rates) (agg : Bool) {j : Split}

/-- The longer tree carries the old middle window forward, and every
new proposal at count one is on a root branch. -/
theorem projected_extends (hj : j ≠ .xy) : p.Extends agg (projected p agg j) := by
  refine ⟨fun t s ht hs _ f => ?_,fun u k hk => ?_⟩
  · rw [projected_run _ _ _ ht hs,centralTrial,star_compare hj.symm,centered_compare hj.symm]
    rfl
  obtain ⟨l,hl⟩ := (common_law p agg).report .xy j
  refine ⟨projected p agg j u.t u.a k,abstain k,abstain 1,l,fun f => ?_⟩
  rw [guard_same,projected_run _ _ _ u.time u.after.le,projected_run _ _ _ u.time u.start,
    fresh]
  match k with
  | 0 => omega
  | 1 =>
    have he : p.additional u agg (abstain 1) l f = common p agg (compare .xy j f) := by
      rw [additional,abstain_cycle,hl,← common_compare p agg hj,guard_same]
    rw [ite_eq_left rfl,he,centralTrial,centralTrial]
    exact remaining _ _ _ _ _ _ (shift_above p u)
  | 2 =>
    rw [ite_eq_right (by decide : (2:ℕ) ≠ 1),abstain_run,centralTrial,centralTrial,zero_compare]
    exact assigned _ _ _ _ _ _ (shift_inside p u)
  | k+3 =>
    rw [ite_eq_right (by omega : k+3 ≠ 1),abstain_run,centralTrial,centralTrial,zero_compare]
    ring

theorem projected_other : Six.Other p agg (projected p agg .xw) := by
  refine ⟨projected_extends p agg (by decide),fun t ht k f => ?_⟩
  rw [projected_run _ _ _ ht le_rfl,projected_run _ _ _ ht le_rfl]
  match k with
  | 0 =>
    have h : Split.xy ≠ .xw := by decide
    simp only [centralTrial,star_compare h,guardClock,mul_zero,Real.exp_zero,one_mul,sub_self,
      zero_mul,add_zero]
    norm_num [fair,add_comm]
  | 1 => simp only [centralTrial,above_zero,zero_compare,neg_zero,zero_mul]
  | 2 => rw [centralTrial,centralTrial,other_symmetric,zero_compare,zero_compare,neg_zero]
  | _+3 => simp only [centralTrial,zero_compare,neg_zero]

end LocusQuartets.Coupling
