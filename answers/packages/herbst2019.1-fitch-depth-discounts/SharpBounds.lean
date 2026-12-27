import DepthDiscounts

namespace DepthDiscounts
open Fitch.Safety

def ratios (w : ℕ → ℝ) : Set ℝ := Set.range (fun n : ℕ => w (n+1)/golden^(n+1))
noncomputable def envelope (w : ℕ → ℝ) : ℝ := sInf (ratios w)
def failureCosts (w : ℕ → ℝ) (P : History Bool → Prop) : Set ℝ :=
  {x | ∃ t, P t ∧ depthCost w t 0 = x}
noncomputable def radius (w : ℕ → ℝ) (P : History Bool → Prop) := sInf (failureCosts w P)
def ambiguousRoot (t : History Bool) := rootSet t ≠ {color t}
def excludesRoot (t : History Bool) := color t ∉ rootSet t

private theorem ratio_nonneg (w : ℕ → ℝ) (hw : ∀ d, 0≤w d) (x : ℝ) (hx : x∈ratios w) : 0≤x := by
  obtain ⟨n,rfl⟩ := hx
  exact div_nonneg (hw _) (pow_nonneg golden_properties.1.le _)

theorem envelope_nonneg (w : ℕ → ℝ) (hw : ∀ d, 0≤w d) : 0≤envelope w :=
  le_csInf (Set.range_nonempty _) (ratio_nonneg w hw)

theorem envelope_lower (w : ℕ → ℝ) (hw : ∀ d, 0≤w d) (d : ℕ) (hd : 1≤d) :
    envelope w * golden^d ≤ w d := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  have pos := pow_pos golden_properties.1 (n+1)
  exact (le_div_iff₀ pos).mp (csInf_le ⟨0,ratio_nonneg w hw⟩ ⟨n,rfl⟩)

theorem envelope_pos_iff (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d) :
    0 < envelope w ↔ ∃ c : ℝ, 0<c ∧ ∀ j, 1≤j → c*golden^j ≤ w j := by
  constructor
  · intro h; exact ⟨_,h,envelope_lower w hw⟩
  · rintro ⟨c,pos,dom⟩
    refine pos.trans_le (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨n,rfl⟩
    exact (le_div_iff₀ (pow_pos golden_properties.1 _)).mpr (dom _ (by omega))

theorem uniform_budgets (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d) :
    ((∃ b : ℝ, 0 < b ∧ ∀ t : History Bool, depthCost w t 0 < b → rootSet t = {color t}) ↔ 0 < envelope w) ∧
    ((∃ b : ℝ, 0 < b ∧ ∀ t : History Bool, depthCost w t 0 < b → color t ∈ rootSet t) ↔ 0 < envelope w) :=
  ⟨(positive_radius_iff w hw).trans (envelope_pos_iff w hw).symm,
   (positive_membership_iff w hw).trans (envelope_pos_iff w hw).symm⟩

theorem nonneg_depth {α} [DecidableEq α] (w : ℕ → ℝ) (hw : ∀ d, 0≤w d)
    (t : History α) (d : ℕ) : 0≤depthCost w t d := by
  induction t generalizing d with
  | leaf => rfl
  | fork a l r il ir =>
    simp only [depthCost]
    have cl : 0 ≤ change a (color l) := by unfold change; split <;> norm_num
    have cr : 0 ≤ change a (color r) := by unfold change; split <;> norm_num
    exact add_nonneg (add_nonneg (mul_nonneg (hw _) (add_nonneg cl cr)) (il _)) (ir _)

theorem ambiguity (n : ℕ) : ambiguousRoot (witnesses n).1 := by
  unfold ambiguousRoot
  rw [(witness_messages n).1,(root_false n).1]
  decide

theorem exclusion (n : ℕ) : excludesRoot (witnesses n).2 := by
  unfold excludesRoot
  rw [(witness_messages n).2,(root_false n).2]
  decide

theorem radius_le (w : ℕ → ℝ) (hw : ∀ d, 0≤w d) (P : History Bool → Prop)
    (t : History Bool) (h : P t) : radius w P ≤ depthCost w t 0 := by
  change sInf (failureCosts w P) ≤ _
  apply csInf_le (s := failureCosts w P) _ ⟨t,h,rfl⟩
  refine ⟨0,?_⟩
  rintro x ⟨s,_,rfl⟩
  exact nonneg_depth w hw s 0

/-- Convex averaging controls both Fibonacci multipliers by their first two values. -/
private theorem fib_max (s : ℕ) (c : ℝ) (h0 : (Nat.fib (1+s):ℝ)*golden ≤ c)
    (h1 : (Nat.fib (2+s):ℝ)*golden^2 ≤ c) (n : ℕ) :
    (Nat.fib (n+1+s):ℝ)*golden^(n+1) ≤ c := by
  have g := golden_properties.1
  have eq : golden^2+golden=1 := by nlinarith [golden_properties.2.2]
  induction n using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => exact h1
  | more n a b =>
    have la := mul_le_mul_of_nonneg_right a (sq_nonneg golden)
    have lb := mul_le_mul_of_nonneg_right b g.le
    rw [show n+2+1+s=(n+1+s)+2 by omega,Nat.fib_add_two,Nat.cast_add,
      show n+1+s+1=n+1+1+s by omega]
    have hc : c*golden^2+c*golden=c := by rw [← mul_add,eq,mul_one]
    simp only [pow_succ] at *
    linarith only [la,lb,hc]

private theorem sharp_fib (n : ℕ) :
    (Nat.fib (n+2):ℝ)*golden^(n+1) ≤ 2*golden^2 ∧
    (Nat.fib (n+3):ℝ)*golden^(n+1) ≤ 2*golden := by
  have gp := golden_properties.1
  have eq := golden_properties.2.2
  have half : 1/2 ≤ golden := by nlinarith [golden_properties.2.1, mul_pos gp (sub_pos.mpr golden_properties.2.1)]
  have small : golden ≤ 2/3 := by nlinarith [sq_nonneg (golden-(2/3))]
  constructor
  · apply fib_max 1
    · norm_num [Nat.fib_add_two]; nlinarith [mul_nonneg gp.le (sub_nonneg.mpr half)]
    · norm_num [Nat.fib_add_two]
  · apply fib_max 2
    · norm_num [Nat.fib_add_two]
    · norm_num [Nat.fib_add_two]; nlinarith [mul_nonneg gp.le (sub_nonneg.mpr small)]

private theorem upper_from_layers (w : ℕ → ℝ) (R c : ℝ) (hc : 0<c)
    (bound : ∀ n : ℕ, R * golden^(n+1) ≤ c*w (n+1)) :
    R ≤ c * envelope w := by
  have h : R/c ≤ envelope w := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    have pos := pow_pos golden_properties.1 (n+1)
    exact (div_le_div_iff₀ hc pos).mpr (by simpa [mul_comm] using bound n)
  simpa [mul_comm] using (div_le_iff₀ hc).mp h

/-- Four comparison inequalities for the literal infima over all binary histories. -/
theorem sharp_comparisons (w : ℕ → ℝ) (hw : ∀ d, 0≤w d) :
    golden*envelope w ≤ radius w ambiguousRoot ∧
    radius w ambiguousRoot ≤ (2*golden^2)*envelope w ∧
    envelope w ≤ radius w excludesRoot ∧
    radius w excludesRoot ≤ (2*golden)*envelope w := by
  classical
  have dom := envelope_lower w hw
  have mpos := envelope_nonneg w hw
  have gpos := golden_properties.1
  refine ⟨?_,?_,?_,?_⟩
  · apply le_csInf (s:=failureCosts w ambiguousRoot) ⟨_,(witnesses 0).1,ambiguity 0,rfl⟩
    rintro _ ⟨t,bad,rfl⟩
    by_cases z : envelope w = 0
    · simpa [z] using nonneg_depth w hw t 0
    · by_contra! low
      apply bad
      exact protect (lt_of_le_of_ne mpos (Ne.symm z)) dom t (by simpa [mul_comm] using low)
  · apply upper_from_layers _ _ _ (by positivity)
    intro n
    have l := radius_le w hw _ _ (ambiguity n)
    rw [(witness_costs w n 0).1] at l
    simp only [zero_add] at l
    exact (mul_le_mul_of_nonneg_right l (pow_nonneg gpos.le _)).trans (by
      rw [mul_right_comm (Nat.fib (n+2):ℝ)]
      exact mul_le_mul_of_nonneg_right (sharp_fib n).1 (hw _))
  · apply le_csInf (s:=failureCosts w excludesRoot) ⟨_,(witnesses 0).2,exclusion 0,rfl⟩
    rintro _ ⟨t,bad,rfl⟩
    exact exclusion_dominates mpos dom t bad
  · apply upper_from_layers _ _ _ (by positivity)
    intro n
    have l := radius_le w hw _ _ (exclusion n)
    rw [(witness_costs w n 0).2] at l
    simp only [zero_add] at l
    exact (mul_le_mul_of_nonneg_right l (pow_nonneg gpos.le _)).trans (by
      rw [mul_right_comm (Nat.fib (n+3):ℝ)]
      exact mul_le_mul_of_nonneg_right (sharp_fib n).2 (hw _))

end DepthDiscounts
