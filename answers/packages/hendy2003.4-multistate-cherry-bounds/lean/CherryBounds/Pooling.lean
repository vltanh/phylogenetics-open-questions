import CherryBounds.Likelihood

namespace CherryBounds
noncomputable section
open Finset
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]

theorem pool_mean_identity (n : I → ℕ) (S : Finset I) (hS : S.Nonempty) :
    poolMean n S * (S.card:ℝ) = ∑ i ∈ S, (n i:ℝ) := by
  have hc : (S.card:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hS.card_pos)
  unfold poolMean
  exact div_mul_cancel₀ _ hc

theorem max_mean_pool_exists (n : I → ℕ) (root : I) :
    ∃ S : Finset I, MaxMeanPool n root S := by
  let F : Finset (Finset I) := univ.filter (fun S => root ∈ S)
  have hF : F.Nonempty := ⟨{root}, by simp [F]⟩
  obtain ⟨S,hS,hmax⟩ := F.exists_max_image (poolMean n) hF
  refine ⟨S, ?_, ?_⟩
  · exact (mem_filter.1 hS).2
  · intro U hU
    exact hmax U (by simp [F,hU])

/-- Choosing a root-containing subset of maximal average count produces the
pooling inequalities, including all ties. -/
theorem max_mean_pool_certificate (n : I → ℕ) (root : I) (S : Finset I)
    (hn : countTotal n ≠ 0) (hmax : MaxMeanPool n root S) :
    PoolCertificate n root S := by
  have hS : S.Nonempty := ⟨root,hmax.1⟩
  have ha := pool_mean_identity n S hS
  have hpos : 0 < poolMean n S := by
    have hN : 0 < (countTotal n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hc : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
    have hu : 0 < poolMean n (univ : Finset I) := by
      simpa [poolMean,countTotal] using div_pos hN hc
    exact hu.trans_le (hmax.2 univ (mem_univ root))
  refine ⟨hmax.1,hpos,?_,?_⟩
  · intro i hi hiroot
    have hroot : root ∈ S.erase i := mem_erase.2 ⟨Ne.symm hiroot,hmax.1⟩
    have hE : (S.erase i).Nonempty := ⟨root,hroot⟩
    have hcard : 0 < ((S.erase i).card:ℝ) := by exact_mod_cast hE.card_pos
    have hm := hmax.2 (S.erase i) hroot
    have hle : (∑ j ∈ S.erase i, (n j:ℝ)) ≤
        poolMean n S * ((S.erase i).card:ℝ) := (div_le_iff₀ hcard).1 hm
    have hsum : (∑ j ∈ S.erase i, (n j:ℝ)) + n i = ∑ j ∈ S, (n j:ℝ) :=
      sum_erase_add _ _ hi
    have hcount : ((S.erase i).card:ℝ)+1=(S.card:ℝ) := by
      exact_mod_cast card_erase_add_one hi
    nlinarith
  · intro i hi
    have hroot : root ∈ insert i S := mem_insert_of_mem hmax.1
    have hcard : 0 < ((insert i S).card:ℝ) := by
      exact_mod_cast (show (insert i S).Nonempty from ⟨root,hroot⟩).card_pos
    have hm := hmax.2 (insert i S) hroot
    have hle : (∑ j ∈ insert i S, (n j:ℝ)) ≤
        poolMean n S * ((insert i S).card:ℝ) := (div_le_iff₀ hcard).1 hm
    rw [sum_insert hi, card_insert_of_notMem hi] at hle
    push_cast at hle
    nlinarith

theorem pool_numerator_sum (n : I → ℕ) (S : Finset I) (hS : S.Nonempty) :
    (∑ i, if i ∈ S then poolMean n S else (n i:ℝ)) = (countTotal n:ℝ) := by
  have ha := pool_mean_identity n S hS
  calc
    _ = (∑ i, (n i:ℝ)) + ∑ i, if i ∈ S then poolMean n S-(n i:ℝ) else 0 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      split_ifs <;> ring
    _ = (countTotal n:ℝ) + ∑ i ∈ S, (poolMean n S-(n i:ℝ)) := by
      rw [Fintype.sum_ite_mem]
      simp [countTotal]
    _ = (countTotal n:ℝ) := by
      rw [sum_sub_distrib]
      simp only [sum_const, nsmul_eq_mul]
      nlinarith

theorem pool_distribution_feasible (n : I → ℕ) (root : I) (S : Finset I)
    (hn : countTotal n ≠ 0) (hcert : PoolCertificate n root S) :
    RootDominates root (poolDistribution n S) := by
  have hN : 0 < (countTotal n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    simp only [poolDistribution, if_neg hn]
    split_ifs
    · exact div_nonneg (le_of_lt hcert.2.1) (le_of_lt hN)
    · positivity
  · simp only [poolDistribution, if_neg hn]
    rw [← sum_div, pool_numerator_sum n S ⟨root,hcert.1⟩]
    exact div_self (ne_of_gt hN)
  · intro i
    simp only [poolDistribution, if_neg hn, if_pos hcert.1]
    by_cases hi : i ∈ S
    · rw [if_pos hi]
    · rw [if_neg hi]
      exact div_le_div_of_nonneg_right (hcert.2.2.2 i hi) (le_of_lt hN)

theorem pool_likelihood_maximum (n : I → ℕ) (root : I) (S : Finset I)
    (hn : countTotal n ≠ 0) (hcert : PoolCertificate n root S)
    (p : I → ℝ) (hp : RootDominates root p) :
    likelihood n p ≤ pairUpper n S := by
  have hN : 0 < (countTotal n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have ha : 0 < poolMean n S := hcert.2.1
  have hfeas := pool_distribution_feasible n root S hn hcert
  apply likelihood_score_certificate n p (poolDistribution n S) hp.1.1 hfeas.1.1
  · intro i hi
    simp only [poolDistribution, if_neg hn]
    by_cases hmem : i ∈ S
    · rw [if_pos hmem]
      exact div_pos ha hN
    · rw [if_neg hmem]
      exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) hN
  · have hdelta : (∑ i ∈ S, ((n i:ℝ)-poolMean n S)*p i) ≤ 0 := by
      have hterm : ∀ i ∈ S, ((n i:ℝ)-poolMean n S)*p i ≤
          ((n i:ℝ)-poolMean n S)*p root := by
        intro i hi
        by_cases hir : i = root
        · rw [hir]
        · exact mul_le_mul_of_nonneg_left (hp.2 i) (by linarith [hcert.2.2.1 i hi hir])
      have hs := sum_le_sum hterm
      rw [← sum_mul, sum_sub_distrib] at hs
      simp only [sum_const, nsmul_eq_mul] at hs
      have hmean := pool_mean_identity n S ⟨root,hcert.1⟩
      have hz : (∑ i ∈ S, (n i:ℝ)) - (S.card:ℝ) * poolMean n S = 0 := by
        nlinarith [hmean]
      simpa only [hz, zero_mul] using hs
    have hterm : ∀ i, (n i:ℝ)*p i/poolDistribution n S i ≤
        (countTotal n:ℝ)*p i + ((countTotal n:ℝ)/poolMean n S) *
          (if i ∈ S then ((n i:ℝ)-poolMean n S)*p i else 0) := by
      intro i
      by_cases hi : i ∈ S
      · simp only [poolDistribution, if_neg hn, if_pos hi]
        apply le_of_eq
        field_simp [ne_of_gt hN, ne_of_gt ha]
        <;> ring
      · simp only [poolDistribution, if_neg hn, if_neg hi, mul_zero, add_zero]
        by_cases hni : n i = 0
        · simp only [hni, Nat.cast_zero, zero_mul, zero_div]
          exact mul_nonneg (le_of_lt hN) (hp.1.1 i)
        · have hniR : (n i:ℝ) ≠ 0 := by exact_mod_cast hni
          apply le_of_eq
          field_simp [hniR,ne_of_gt hN]
          <;> ring
    have hs := sum_le_sum (s := (univ : Finset I)) (fun i hi => hterm i)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.1.2, mul_one,
      Fintype.sum_ite_mem] at hs
    have hprod : (countTotal n:ℝ)/poolMean n S *
        (∑ i ∈ S, ((n i:ℝ)-poolMean n S)*p i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (div_pos hN ha)) hdelta
    linarith

theorem pooled_relaxation_exact (n : I → ℕ) (root : I) (S : Finset I)
    (hn : countTotal n ≠ 0) (hcert : PoolCertificate n root S) :
    IsGreatest {L : ℝ | ∃ p : I → ℝ, RootDominates root p ∧ L = likelihood n p}
      (pairUpper n S) := by
  constructor
  · exact ⟨poolDistribution n S, pool_distribution_feasible n root S hn hcert, rfl⟩
  · rintro L ⟨p,hp,rfl⟩
    exact pool_likelihood_maximum n root S hn hcert p hp

end
end CherryBounds
