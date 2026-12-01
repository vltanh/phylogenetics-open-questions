module
public import DependentQuartets.Witness
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

def wrongPatternLaw : Law Pattern where
  mass x := if evidence x = .wrongA then 1/2 else 0
  nonneg x := by split <;> norm_num
  normalized := by norm_num [sum_patterns,evidence]

set_option maxHeartbeats 1000000 in
theorem witness_wrong_part (mode : Sampling) (q : ℝ) (hq : 0 ≤ q) (hc : q ≤ cap mode)
    (x : Pattern) :
    (if wrong x then witnessLaw mode q x else 0) = q*wrongPatternLaw.mass x := by
  have q1 : 1-q ≠ 0 := by have := hc.trans_lt (cap_lt_one mode); linarith
  have den : 1+q/(1-q) ≠ 0 := by
    have eq : 1+q/(1-q) = 1/(1-q) := by field_simp; ring
    rw [eq]
    exact one_div_ne_zero q1
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
    cases mode <;> norm_num [wrong,witnessLaw,wrongPatternLaw,evidence,varies,
      Fin.exists_fin_succ,h0,h1,h2,h3] <;> field_simp [q1,den] <;> ring

theorem witness_bad_zero (mode : Sampling) (q : ℝ) (x : Pattern)
    (bad : evidence x = .truth ∨ evidence x = .wrongB) : witnessLaw mode q x = 0 := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
    simp [evidence,h0,h1,h2,h3] at bad <;>
    cases mode <;> simp [witnessLaw,h0,h1,h2,h3]

def neutralPatternLaw (mode : Sampling) (q : ℝ) (hq : 0 ≤ q) (hc : q ≤ cap mode) : Law Pattern where
  mass x := if wrong x then 0 else witnessLaw mode q x/(1-q)
  nonneg x := by
    have qlt := hc.trans_lt (cap_lt_one mode)
    split
    · exact le_rfl
    · exact div_nonneg (witness_nonneg mode q hq hc x) (by linarith)
  normalized := by
    have qlt := hc.trans_lt (cap_lt_one mode)
    have eq : (∑ x : Pattern, if wrong x then 0 else witnessLaw mode q x) = 1-q := by
      have splitSum : (∑ x : Pattern, witnessLaw mode q x) =
          (∑ x : Pattern, if wrong x then witnessLaw mode q x else 0)+
          (∑ x : Pattern, if wrong x then 0 else witnessLaw mode q x) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        split <;> simp
      have stats := witness_masses_concrete mode q hq hc
      dsimp [eventMass] at stats
      linarith [stats.1,stats.2.2]
    calc
      _ = (∑ x : Pattern, if wrong x then 0 else witnessLaw mode q x)/(1-q) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x hx
        split <;> simp
      _ = 1 := by rw [eq]; exact div_self (by linarith)

theorem witness_decomposition (mode : Sampling) (q : ℝ) (hq : 0 ≤ q) (hc : q ≤ cap mode)
    (x : Pattern) :
    q*wrongPatternLaw.mass x+(1-q)*(neutralPatternLaw mode q hq hc).mass x = witnessLaw mode q x := by
  have qlt := hc.trans_lt (cap_lt_one mode)
  have splitPart := witness_wrong_part mode q hq hc x
  by_cases h : wrong x
  · simp only [h,ite_true] at splitPart
    simp only [neutralPatternLaw,h,ite_true,mul_zero,add_zero]
    exact splitPart.symm
  · have zero : q*wrongPatternLaw.mass x = 0 := by simpa [h] using splitPart.symm
    simp [zero,neutralPatternLaw,h]
    have den : 1-q ≠ 0 := by linarith
    field_simp

theorem wrongPattern_support (x : Pattern) (mass : wrongPatternLaw.mass x ≠ 0) : evidence x = .wrongA := by
  by_contra h
  exact mass (by simp [wrongPatternLaw,h])

theorem neutralPattern_support (mode : Sampling) (q : ℝ) (hq : 0 ≤ q) (hc : q ≤ cap mode)
    (x : Pattern) (mass : (neutralPatternLaw mode q hq hc).mass x ≠ 0) : evidence x = .neutral := by
  have hw : ¬wrong x := by intro h; exact mass (by simp [neutralPatternLaw,h])
  have nonzero : witnessLaw mode q x ≠ 0 := by
    intro h
    exact mass (by simp [neutralPatternLaw,hw,h])
  cases h : evidence x
  · rfl
  · exact (nonzero (witness_bad_zero mode q x (Or.inl h))).elim
  · exact (hw (by simp [wrong,h])).elim
  · exact (nonzero (witness_bad_zero mode q x (Or.inr h))).elim

end DependentQuartets
