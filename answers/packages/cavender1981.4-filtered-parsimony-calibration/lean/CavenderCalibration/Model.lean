import CavenderCalibration.Defs

noncomputable section
open scoped BigOperators
namespace CavenderCalibration

theorem stationary_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : Bool) :
    0 ≤ stationary p x := by
  cases x <;> simp [stationary] <;> linarith

theorem transition_nonneg {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x y : Bool) :
    0 ≤ transition p r x y := by
  unfold transition
  apply add_nonneg
  · apply mul_nonneg hr0
    split_ifs <;> norm_num
  · exact mul_nonneg (by linarith) (stationary_nonneg hp0 hp1 y)

theorem site_nonneg {m : Params} (h : Valid m) (x : Pattern) :
    0 ≤ siteProb m x := by
  rcases h with ⟨hp0, hp1, ha0, ha1, hb0, hb1, ht0, ht1, hc0, hc1, hd0, hd1⟩
  apply Finset.sum_nonneg
  intro r _
  apply Finset.sum_nonneg
  intro s _
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (stationary_nonneg hp0 hp1 r)
            (transition_nonneg hp0 hp1 ha0 ha1 r x.1))
          (transition_nonneg hp0 hp1 hb0 hb1 r x.2.1))
        (transition_nonneg hp0 hp1 ht0 ht1 r s))
      (transition_nonneg hp0 hp1 hc0 hc1 s x.2.2.1))
    (transition_nonneg hp0 hp1 hd0 hd1 s x.2.2.2)

theorem site_total (m : Params) : (∑ x : Pattern, siteProb m x) = 1 := by
  simp [siteProb, transition, stationary, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

set_option maxHeartbeats 3000000 in
/-- Direct finite expansion of the five affine transition factors. -/
theorem site_corner_expansion (m : Params) (x : Pattern) :
    siteProb m x = ∑ z : Corner, cornerWeight m z * siteProb (cornerParams m z) x := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [siteProb, transition, stationary, cornerWeight, bernoulliWeight,
      cornerParams, endpoint, Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

theorem corner_weight_nonneg {m : Params} (h : Valid m) (z : Corner) :
    0 ≤ cornerWeight m z := by
  rcases h with ⟨_, _, ha0, ha1, hb0, hb1, ht0, ht1, hc0, hc1, hd0, hd1⟩
  have hb : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ q : Bool, 0 ≤ bernoulliWeight r q := by
    intro r h0 h1 q
    cases q <;> simp [bernoulliWeight] <;> linarith
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg (hb _ ha0 ha1 _) (hb _ hb0 hb1 _))
        (hb _ ht0 ht1 _))
      (hb _ hc0 hc1 _))
    (hb _ hd0 hd1 _)

set_option maxHeartbeats 3000000 in
/-- The only nontrivial corner gap is 2u(2-7u), with 0≤u≤1/4. -/
theorem corner_gap_nonneg (m : Params) (hp0 : 0 ≤ m.p) (hp1 : m.p ≤ 1)
    (z : Corner) :
    0 ≤ variableMass (cornerParams m z) - 3 * wrongMass (cornerParams m z) := by
  have hu : 0 ≤ m.p * (1 - m.p) := mul_nonneg hp0 (by linarith)
  have hub : m.p * (1 - m.p) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (m.p - 1 / 2)]
  have hf : 0 ≤ 2 * (m.p * (1 - m.p)) * (2 - 7 * (m.p * (1 - m.p))) := by
    exact mul_nonneg (mul_nonneg (by norm_num) hu) (by linarith)
  rcases z with ⟨a, b, t, c, d⟩
  cases a <;> cases b <;> cases t <;> cases c <;> cases d <;>
    norm_num [variableMass, wrongMass, variablePattern, wrongPattern, supportA, supportB,
      siteProb, transition, stationary, cornerParams, endpoint,
      Fintype.sum_prod_type, Fintype.sum_bool] <;> nlinarith

theorem gap_corner_expansion (m : Params) :
    variableMass m - 3 * wrongMass m =
      ∑ z : Corner, cornerWeight m z *
        (variableMass (cornerParams m z) - 3 * wrongMass (cornerParams m z)) := by
  have expand (P : Pattern → Bool) :
      (∑ x : Pattern, if P x then siteProb m x else 0) =
        ∑ z : Corner, cornerWeight m z *
          (∑ x : Pattern, if P x then siteProb (cornerParams m z) x else 0) := by
    calc
      _ = ∑ x : Pattern, ∑ z : Corner, cornerWeight m z *
          (if P x then siteProb (cornerParams m z) x else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        cases h : P x
        · simp [h]
        · simpa [h] using site_corner_expansion m x
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.mul_sum]
  change (∑ x : Pattern, if variablePattern x then siteProb m x else 0) -
    3 * (∑ x : Pattern, if wrongPattern x then siteProb m x else 0) = _
  rw [expand variablePattern, expand wrongPattern, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  change cornerWeight m z * variableMass (cornerParams m z) -
    3 * (cornerWeight m z * wrongMass (cornerParams m z)) = _
  ring

/-- The sharp one-site inequality includes both incompatible splits simultaneously. -/
theorem three_wrong_le_variable {m : Params} (h : Valid m) :
    3 * wrongMass m ≤ variableMass m := by
  have hp0 : 0 ≤ m.p := h.1
  have hp1 : m.p ≤ 1 := h.2.1
  have hn : 0 ≤ variableMass m - 3 * wrongMass m := by
    rw [gap_corner_expansion]
    exact Finset.sum_nonneg fun z _ =>
      mul_nonneg (corner_weight_nonneg h z) (corner_gap_nonneg m hp0 hp1 z)
  linarith

theorem law_nonneg (s : Site) (x : Pattern) : 0 ≤ law s x := by
  unfold law
  split_ifs
  · exact div_nonneg (site_nonneg s.valid x) (le_of_lt s.variable_pos)
  · norm_num

theorem law_total (s : Site) : (∑ x : Pattern, law s x) = 1 := by
  have hid (x : Pattern) : law s x =
      (if variablePattern x then siteProb s.params x else 0) / variableMass s.params := by
    cases h : variablePattern x <;> simp [law, h]
  simp_rw [hid]
  rw [← Finset.sum_div]
  change variableMass s.params / variableMass s.params = 1
  exact div_self (ne_of_gt s.variable_pos)

theorem wrong_implies_variable (x : Pattern) (h : wrongPattern x = true) :
    variablePattern x = true := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [wrongPattern, supportA, supportB, variablePattern]

theorem wrong_rate_eq (s : Site) :
    wrongRate s = wrongMass s.params / variableMass s.params := by
  have hid (x : Pattern) : (if wrongPattern x then law s x else 0) =
      (if wrongPattern x then siteProb s.params x else 0) / variableMass s.params := by
    cases h : wrongPattern x
    · simp [h]
    · simp [h, law, wrong_implies_variable x h]
  simp only [wrongRate]
  simp_rw [hid]
  rw [← Finset.sum_div]
  rfl

theorem wrong_rate_nonneg (s : Site) : 0 ≤ wrongRate s := by
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact law_nonneg s x
  · norm_num

theorem wrong_rate_le_third (s : Site) : wrongRate s ≤ 1 / 3 := by
  rw [wrong_rate_eq, div_le_iff₀ s.variable_pos]
  linarith [three_wrong_le_variable s.valid]

theorem law_split (s : Site) (A B : ℝ) :
    (∑ x : Pattern, law s x * (if wrongPattern x then A else B)) =
      wrongRate s * A + (1 - wrongRate s) * B := by
  have hid (x : Pattern) : law s x * (if wrongPattern x then A else B) =
      (if wrongPattern x then law s x else 0) * A +
        (law s x - (if wrongPattern x then law s x else 0)) * B := by
    cases h : wrongPattern x <;> simp [h] <;> ring
  simp_rw [hid]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_sub_distrib, law_total]
  rfl

theorem worst_rate : wrongRate worstSite = 1 / 3 := by
  norm_num [wrongRate, law, worstSite, worstParams, wrongPattern, supportA, supportB,
    variableMass, variablePattern, siteProb, stationary, transition,
    Fintype.sum_prod_type, Fintype.sum_bool]

theorem worst_support (x : Pattern) (h : ¬ Allowed x) : law worstSite x = 0 := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Allowed, supportTrue, supportB] at h <;>
    norm_num [law, worstSite, worstParams, variablePattern, variableMass,
      siteProb, transition, stationary, Fintype.sum_prod_type, Fintype.sum_bool]

end CavenderCalibration
