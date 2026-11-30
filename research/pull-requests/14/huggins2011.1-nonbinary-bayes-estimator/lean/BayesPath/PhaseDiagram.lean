import BayesPath.Main
import Mathlib.Tactic.Ring

namespace BayesPath
set_option maxHeartbeats 1000000

theorem risk_target (q : Real) : risk q target = 13 - 5*q := by
  unfold risk
  rw [target_costs.1, target_costs.2]
  norm_num
  ring

theorem risk_classA (q : Real) (T : Tree) (h : T ∈ classA) :
    risk q T = 43/3 - 9*q := by
  obtain ⟨ha,hb⟩ := support_costs.1 T h
  unfold risk
  rw [ha,hb]
  norm_num
  ring

theorem risk_classB (q : Real) (T : Tree) (h : T ∈ classB) :
    risk q T = 32/3 + (11/3)*q := by
  obtain ⟨ha,hb⟩ := support_costs.2 T h
  unfold risk
  rw [ha,hb]
  norm_num
  ring

lemma weighted_lower (a b q : Real) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : 24 ≤ a) (hb : 39 ≤ b) :
    13 - 5*q ≤ (q*a + (1-q)*b)/3 := by
  have hp := mul_nonneg hq0 (sub_nonneg.mpr ha)
  have hp' := mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hb)
  nlinarith only [hp, hp']

lemma weighted_strict (a b q : Real) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 24 ≤ a) (hb : 39 ≤ b) (hs : 63 < a + b) :
    13 - 5*q < (q*a + (1-q)*b)/3 := by
  have hp : 0 < q*(a-24)+(1-q)*(b-39) := by
    rcases lt_or_eq_of_le ha with hpos | heq
    · exact add_pos_of_pos_of_nonneg (mul_pos hq0 (sub_pos.mpr hpos))
        (mul_nonneg (by linarith) (sub_nonneg.mpr hb))
    · have hpos : 0 < b-39 := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hq0.le (sub_nonneg.mpr ha))
        (mul_pos (by linarith) hpos)
  nlinarith only [hp]

lemma dominated_risk (q : Real) (T : Tree) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : 24 ≤ costA T) (hb : 39 ≤ costB T) : risk q target ≤ risk q T := by
  have ha' : (24 : Real) ≤ costA T := by exact_mod_cast ha
  have hb' : (39 : Real) ≤ costB T := by exact_mod_cast hb
  rw [risk_target]
  exact weighted_lower (costA T) (costB T) q hq0 hq1 ha' hb'

lemma strictly_dominated_risk (q : Real) (T : Tree) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 24 ≤ costA T) (hb : 39 ≤ costB T) (hs : 63 < costA T + costB T) :
    risk q target < risk q T := by
  have ha' : (24 : Real) ≤ costA T := by exact_mod_cast ha
  have hb' : (39 : Real) ≤ costB T := by exact_mod_cast hb
  have hs' : (63 : Real) < (costA T : Real) + costB T := by exact_mod_cast hs
  rw [risk_target]
  exact weighted_strict (costA T) (costB T) q hq0 hq1 ha' hb' hs'

/-- All 236 actions reduce to three exact risk comparisons for this posterior family. -/
theorem bayes_three_way (q : Real) (T : Tree) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsBayes q T ↔ Valid T ∧ risk q T ≤ risk q target ∧
      risk q T ≤ risk q (1,4,11) ∧ risk q T ≤ risk q (1,8,11) := by
  constructor
  · intro h
    exact ⟨h.1, h.2 target (by decide), h.2 (1,4,11) (by decide),
      h.2 (1,8,11) (by decide)⟩
  · rintro ⟨hT,h0,hA,hB⟩
    refine ⟨hT, ?_⟩
    intro U hU
    rcases frontier_certificate U hU with h | h | h | ⟨ha,hb,_⟩
    · have heq : risk q U = risk q (1,4,11) := by
        rw [risk_classA q U h, risk_classA q (1,4,11) (by decide)]
      rw [heq]
      exact hA
    · subst U
      exact h0
    · have heq : risk q U = risk q (1,8,11) := by
        rw [risk_classB q U h, risk_classB q (1,8,11) (by decide)]
      rw [heq]
      exact hB
    · exact h0.trans (dominated_risk q U hq0 hq1 ha hb)

/-- Complete phase diagram, including every tie at the two transition parameters. -/
theorem phase_diagram (q : Real) (T : Tree) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsBayes q T ↔
      (T ∈ classB ∧ q ≤ 7/26) ∨
      (T = target ∧ 7/26 ≤ q ∧ q ≤ 1/3) ∨
      (T ∈ classA ∧ 1/3 ≤ q) := by
  constructor
  · intro h
    obtain ⟨hT,h0,hA,hB⟩ := (bayes_three_way q T hq0 hq1).1 h
    rcases frontier_certificate T hT with ht | ht | ht | ⟨ha,hb,hs⟩
    · right; right
      refine ⟨ht, ?_⟩
      rw [risk_classA q T ht, risk_target] at h0
      linarith only [h0]
    · right; left
      subst T
      rw [risk_target, risk_classA q (1,4,11) (by decide)] at hA
      rw [risk_target, risk_classB q (1,8,11) (by decide)] at hB
      exact ⟨rfl, by linarith only [hB], by linarith only [hA]⟩
    · left
      refine ⟨ht, ?_⟩
      rw [risk_classB q T ht, risk_target] at h0
      linarith only [h0]
    · exfalso
      by_cases hz : q = 0
      · subst q
        rw [risk_classB 0 (1,8,11) (by decide)] at hB
        unfold risk at hB
        have hb' : (39 : Real) ≤ costB T := by exact_mod_cast hb
        norm_num at hB
        linarith only [hB, hb']
      by_cases ho : q = 1
      · subst q
        rw [risk_classA 1 (1,4,11) (by decide)] at hA
        unfold risk at hA
        have ha' : (24 : Real) ≤ costA T := by exact_mod_cast ha
        norm_num at hA
        linarith only [hA, ha']
      have hp := strictly_dominated_risk q T (lt_of_le_of_ne hq0 (Ne.symm hz))
        (lt_of_le_of_ne hq1 ho) ha hb (by omega)
      exact (not_lt_of_ge h0) hp
  · rintro (⟨ht,hq⟩ | ⟨rfl,hqL,hqR⟩ | ⟨ht,hq⟩)
    · have hT : Valid T :=
        (support_binary.1 T (List.mem_append.mpr (Or.inr ht))).1
      apply (bayes_three_way q T hq0 hq1).2
      refine ⟨hT, ?_, ?_, ?_⟩
      · rw [risk_classB q T ht, risk_target]
        linarith only [hq]
      · rw [risk_classB q T ht, risk_classA q (1,4,11) (by decide)]
        linarith only [hq]
      · rw [risk_classB q T ht, risk_classB q (1,8,11) (by decide)]
    · apply (bayes_three_way q target hq0 hq1).2
      refine ⟨support_binary.2.1, le_rfl, ?_, ?_⟩
      · rw [risk_target, risk_classA q (1,4,11) (by decide)]
        linarith only [hqR]
      · rw [risk_target, risk_classB q (1,8,11) (by decide)]
        linarith only [hqL]
    · have hT : Valid T :=
        (support_binary.1 T (List.mem_append.mpr (Or.inl ht))).1
      apply (bayes_three_way q T hq0 hq1).2
      refine ⟨hT, ?_, ?_, ?_⟩
      · rw [risk_classA q T ht, risk_target]
        linarith only [hq]
      · rw [risk_classA q T ht, risk_classA q (1,4,11) (by decide)]
      · rw [risk_classA q T ht, risk_classB q (1,8,11) (by decide)]
        linarith only [hq]

end BayesPath
