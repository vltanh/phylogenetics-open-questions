module
public import FixedTaxonLikelihood.ExampleDefs
public import FixedTaxonLikelihood.Threshold

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihoodProof

def K (x : Parameters 5) (e : Fin 5) (a b : Fin 4) : ℝ :=
  eval₂ (algebraMap ℚ ℝ) x (channel e a b)

lemma row (x : Parameters 5) (e : Fin 5) (a : Fin 4) :
    ∑ b, K x e a b = 1 := by
  simp [K,channel_eval,sum_add_distrib]
  ring

lemma quartet_eval (x : Parameters 5) (i j k l : Fin 4) :
    quartetProb x (i,j,k,l) = (1/4) * ∑ a, K x 0 a i * K x 1 a j *
      ∑ b, K x 2 a b * (K x 3 b k * K x 4 b l) := by
  simp [quartetProb,site,quartetPlan,pruning,K]

lemma marginal (x : Parameters 5) (i j : Fin 4) :
    ∑ k : Fin 4, ∑ l : Fin 4, quartetProb x (i,j,k,l) =
      (1/4) * ∑ a, K x 0 a i * K x 1 a j := by
  have hl (k : Fin 4) (a : Fin 4) :
      ∑ l : Fin 4, ∑ b, K x 2 a b * (K x 3 b k * K x 4 b l) =
      ∑ b, K x 2 a b * K x 3 b k := by
    rw [sum_comm]
    simp only [← mul_sum,row,mul_one]
  have hk (a : Fin 4) : ∑ k, ∑ b, K x 2 a b * K x 3 b k = 1 := by
    rw [sum_comm]
    simp only [← mul_sum,row,mul_one]
  have ht (k : Fin 4) : ∑ l : Fin 4, quartetProb x (i,j,k,l) =
      (1/4) * ∑ a, K x 0 a i * K x 1 a j * ∑ b, K x 2 a b * K x 3 b k := by
    simp only [quartet_eval,← mul_sum]
    rw [sum_comm]
    simp only [← mul_sum,hl]
  simp only [ht,← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum,hk,mul_one]

lemma quartet_mass (x : Parameters 5) : ∑ s, quartetProb x s = 1 := by
  simp only [Fintype.sum_prod_type,marginal,← mul_sum]
  have h (i : Fin 4) : ∑ j, ∑ a, K x 0 a i * K x 1 a j = 1 := by
    rw [sum_comm]
    simp only [← mul_sum,row,mul_one]
    exact channel_total (by decide : 2 ≤ 4) x 0 i
  simp [h]


lemma nonuniform (x : Parameters 5) (hx : ∀ i, 0 < x i) :
    ¬ ∀ s, quartetProb x s = 1/256 := by
  intro h
  have he := marginal x 0 0
  norm_num [h, K,channel_eval,Fin.sum_univ_four] at he
  linarith [mul_pos (hx 0) (hx 1)]

lemma uniform_zero (s : Four) : quartetProb 0 s = 1/256 := by
  obtain ⟨i,j,k,l⟩ := s
  simp only [quartet_eval,K,channel_eval, Pi.zero_apply, ite_self]
  norm_num

lemma uniform_strict (x : Parameters 5) (hx : x ∈ cube 5)
    (hne : ¬ ∀ s, quartetProb x s = 1/256) : allPatterns x < allPatterns 0 := by
  have hp (s) : 0 < quartetProb 0 s := by rw [uniform_zero]; norm_num
  have hz : 0 < allPatterns 0 := prod_pos (fun s _ => hp s)
  by_cases h : ∀ s, 0 < quartetProb x s
  · let g := fun s => quartetProb x s / quartetProb 0 s
    have hg (s) : 0 < g s := div_pos (h s) (hp s)
    obtain ⟨s,hs⟩ := not_forall.mp hne
    have hgs : g s ≠ 1 := by
      intro he
      exact hs (((div_eq_one_iff_eq (hp s).ne').mp he).trans (uniform_zero s))
    have hl : ∑ i, Real.log (g i) < ∑ i, (g i - 1) :=
      sum_lt_sum (fun i _ => Real.log_le_sub_one_of_pos (hg i))
        ⟨s,mem_univ s, Real.log_lt_sub_one_of_pos (hg s) hgs⟩
    have he : ∑ i, (g i - 1) = 0 := by
      simp only [g,uniform_zero,sum_sub_distrib,← sum_div,quartet_mass,sum_const,
        nsmul_eq_mul,card_univ]
      norm_num [Four]
    rw [he,← Real.log_prod (fun i _ => (hg i).ne'),
      Real.log_neg_iff (prod_pos fun i _ => hg i)] at hl
    unfold g at hl
    rw [prod_div_distrib] at hl
    exact (div_lt_one hz).mp hl
  · obtain ⟨s,hs⟩ := not_forall.mp h
    have hn : 0 ≤ quartetProb x s := (site_bounds (by decide : 2 ≤ 4) quartetPlan
      ![s.1,s.2.1,s.2.2.1,s.2.2.2] x hx).1
    have he : allPatterns x = 0 := prod_eq_zero (mem_univ s) (le_antisymm (not_lt.mp hs) hn)
    exact he.trans_lt hz

/-- `prop:quartet` Uniform labeled patterns have no finite-length maximizer. -/
theorem uniform_optimum (x : Parameters 5) (hx : x ∈ cube 5) :
    allPatterns x ≤ allPatterns 0 ∧
    (allPatterns x = allPatterns 0 ↔ ∀ s, quartetProb x s = 1/256) ∧
    ((∀ i, 0 < x i) → allPatterns x < allPatterns 0) := by
  refine ⟨?_, ?_, fun hp => uniform_strict x hx (nonuniform x hp)⟩
  · by_cases h : ∀ s, quartetProb x s = 1/256
    · exact (prod_congr rfl (fun s _ => (h s).trans (uniform_zero s).symm)).le
    · exact (uniform_strict x hx h).le
  · constructor
    · exact fun h => by_contra fun he => (uniform_strict x hx he).ne h
    · exact fun h => prod_congr rfl (fun s _ => (h s).trans (uniform_zero s).symm)

end FixedTaxonLikelihoodProof
