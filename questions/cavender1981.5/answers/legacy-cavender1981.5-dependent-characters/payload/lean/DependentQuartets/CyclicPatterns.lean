module
public import DependentQuartets.CyclicMarks
public import DependentQuartets.MarkedPatterns
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

instance block_neZero (B : Block) : NeZero B.b := ⟨by have := B.positive; omega⟩

def cyclicPatterns (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode) (d : ℕ) : Law (Outcome B) :=
  (Law.uniform : Law (Fin B.b)).bind (fun r => markedPatterns mode B capB (cyclicMark B.b d r))

theorem cyclic_patterns_counts (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (d : ℕ) (hd : d ≤ B.b) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ x : Outcome B, (cyclicPatterns mode B capB d).mass x*
      F (count B .truth x) (count B .wrongA x) (count B .wrongB x)) = F 0 d 0 := by
  rw [cyclicPatterns,Law.sum_bind]
  have inner (r : Fin B.b) :
      (∑ x, (markedPatterns mode B capB (cyclicMark B.b d r)).mass x*
        F (count B .truth x) (count B .wrongA x) (count B .wrongB x)) = F 0 d 0 := by
    apply law_sum_constant
    intro x mass
    obtain ⟨ht,hb,ha⟩ := marked_counts mode B capB (cyclicMark B.b d r) x mass
    have card : (Finset.univ.filter (fun i => cyclicMark B.b d r i = true)).card = d := by
      have h := cyclic_count B.b d hd r
      simp only [Finset.sum_boole] at h
      exact_mod_cast h
    rw [ht,hb,ha,card]
  simp_rw [inner]
  rw [← Finset.sum_mul,Law.normalized,one_mul]

theorem cyclic_patterns_marginal (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (d : ℕ) (hd : d ≤ B.b) (i : Fin B.b) (p : Pattern) :
    (∑ x : Outcome B, if x i = p then (cyclicPatterns mode B capB d).mass x else 0) =
      (d:ℝ)/B.b*wrongPatternLaw.mass p+
        (1-(d:ℝ)/B.b)*(neutralPatternLaw mode B.q B.pos capB).mass p := by
  have bindEq := Law.sum_bind (Law.uniform : Law (Fin B.b))
    (fun r => markedPatterns mode B capB (cyclicMark B.b d r))
    (fun x : Outcome B => if x i = p then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at bindEq
  change (∑ x : Outcome B, if x i = p then
    ((Law.uniform : Law (Fin B.b)).bind (fun r => markedPatterns mode B capB (cyclicMark B.b d r))).mass x else 0) = _
  rw [bindEq]
  simp_rw [marked_marginal]
  let W := wrongPatternLaw.mass p
  let Z := (neutralPatternLaw mode B.q B.pos capB).mass p
  have point (r : Fin B.b) : (if cyclicMark B.b d r i then W else Z) =
      (if cyclicMark B.b d r i then (1:ℝ) else 0)*(W-Z)+Z := by
    cases h : cyclicMark B.b d r i <;> simp <;> ring
  simp only [Law.uniform,Fintype.card_fin]
  change (∑ r : Fin B.b, (1/(B.b:ℝ))*(if cyclicMark B.b d r i then W else Z)) = _
  rw [← Finset.mul_sum]
  simp_rw [point]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,cyclic_marginal B.b d hd i]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp [W,Z]
  have bne : (B.b:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne B.b)
  field_simp [bne]
  ring

end DependentQuartets
