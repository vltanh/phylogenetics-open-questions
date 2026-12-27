module
public import DependentQuartets.UniformSubsets
public import DependentQuartets.MarkedPatterns
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

def uniformPatterns (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (d : ℕ) (hd : d ≤ B.b) : Law (Outcome B) :=
  (uniformSubsets B.b d hd).bind (fun S =>
    markedPatterns mode B capB (fun i => decide (i ∈ S.val)))

theorem uniform_patterns_counts (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (d : ℕ) (hd : d ≤ B.b) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ x : Outcome B, (uniformPatterns mode B capB d hd).mass x*
      F (count B .truth x) (count B .wrongA x) (count B .wrongB x)) = F 0 d 0 := by
  rw [uniformPatterns,Law.sum_bind]
  have inner (S : SizedSubset B.b d) :
      (∑ x, (markedPatterns mode B capB (fun i => decide (i ∈ S.val))).mass x*
        F (count B .truth x) (count B .wrongA x) (count B .wrongB x)) = F 0 d 0 := by
    apply law_sum_constant
    intro x mass
    obtain ⟨ht,hb,ha⟩ := marked_counts mode B capB (fun i => decide (i ∈ S.val)) x mass
    have card : (Finset.univ.filter (fun i => decide (i ∈ S.val) = true)).card = d := by
      simpa using S.property
    rw [ht,hb,ha,card]
  simp_rw [inner]
  rw [← Finset.sum_mul,Law.normalized,one_mul]

theorem uniform_patterns_marginal (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (d : ℕ) (hd : d ≤ B.b) (i : Fin B.b) (p : Pattern) :
    (∑ x : Outcome B, if x i = p then (uniformPatterns mode B capB d hd).mass x else 0) =
      (d:ℝ)/B.b*wrongPatternLaw.mass p+
        (1-(d:ℝ)/B.b)*(neutralPatternLaw mode B.q B.pos capB).mass p := by
  have bindEq := Law.sum_bind (uniformSubsets B.b d hd)
    (fun S => markedPatterns mode B capB (fun i => decide (i ∈ S.val)))
    (fun x : Outcome B => if x i = p then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at bindEq
  rw [uniformPatterns,bindEq]
  simp_rw [marked_marginal,decide_eq_true_eq]
  let W := wrongPatternLaw.mass p
  let Z := (neutralPatternLaw mode B.q B.pos capB).mass p
  let P := uniformSubsets B.b d hd
  have point (S : SizedSubset B.b d) : P.mass S*(if i ∈ S.val then W else Z) =
      (if i ∈ S.val then P.mass S else 0)*(W-Z)+P.mass S*Z := by
    by_cases h : i ∈ S.val <;> simp [h] <;> ring
  change (∑ S : SizedSubset B.b d, P.mass S*(if i ∈ S.val then W else Z)) = _
  simp_rw [point]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,P.normalized,one_mul]
  rw [uniform_subset_marginal B.b d B.positive hd i]
  dsimp [W,Z]
  ring

end DependentQuartets
