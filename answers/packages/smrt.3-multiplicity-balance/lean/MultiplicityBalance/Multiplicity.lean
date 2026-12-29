import MultiplicityBalance.MSC

set_option autoImplicit false

namespace MultiplicityBalance

open scoped BigOperators

variable {S L : Type*} [Fintype L] [Nonempty L]

theorem pair_total_positive (counts : S → L → ℝ) (lengths : L → ℝ)
    (hc : ∀ a l, 0 < counts a l) (hk : ∀ l, 0 < lengths l) (a b : S) :
    0 < pairTotal counts lengths a b := by
  exact Finset.sum_pos (fun l _ => mul_pos (mul_pos (hk l) (hc a l)) (hc b l))
    Finset.univ_nonempty

theorem equal_profiles_give_row_proportionality
    (counts : S → L → ℝ) (lengths : L → ℝ)
    (hc : ∀ a l, 0 < counts a l) (hk : ∀ l, 0 < lengths l)
    (a b c : S) (h : pairProfile counts lengths a b = pairProfile counts lengths a c) :
    ∀ l, counts b l = (pairTotal counts lengths a b / pairTotal counts lengths a c) * counts c l := by
  have hB := (pair_total_positive counts lengths hc hk a b).ne'
  intro l
  have hp : counts b l / pairTotal counts lengths a b =
      counts c l / pairTotal counts lengths a c := by
    apply mul_left_cancel₀ (mul_ne_zero (hk l).ne' (hc a l).ne')
    simpa only [pairProfile, pairMass, mul_div_assoc] using congrFun h l
  calc
    counts b l = (counts b l / pairTotal counts lengths a b) *
        pairTotal counts lengths a b := by field_simp [hB]
    _ = (counts c l / pairTotal counts lengths a c) *
        pairTotal counts lengths a b := by rw [hp]
    _ = _ := by ring

theorem profiles_equal_of_row_scaling (counts : S → L → ℝ) (lengths : L → ℝ)
    (a b c : S) (k : ℝ) (hk : k ≠ 0) (h : ∀ l, counts b l = k * counts c l) :
    pairProfile counts lengths a b = pairProfile counts lengths a c := by
  have hm (l : L) : pairMass counts lengths a b l = k * pairMass counts lengths a c l := by
    simp only [pairMass, h]
    ring
  have ht : pairTotal counts lengths a b = k * pairTotal counts lengths a c := by
    simp only [pairTotal, hm, Finset.mul_sum]
  funext l
  simp only [pairProfile, hm, ht]
  exact mul_div_mul_left _ _ hk

theorem rank_one_implies_balanced (counts : S → L → ℝ) (lengths : L → ℝ)
    (hc : ∀ a l, 0 < counts a l) (h : RankOneCounts counts) :
    BalancedCounts counts lengths := by
  classical
  let t : L := Classical.choice inferInstance
  intro a b c hab hac hbc
  apply profiles_equal_of_row_scaling counts lengths a b c (counts b t / counts c t)
  · exact div_ne_zero (hc b t).ne' (hc c t).ne'
  · intro l
    calc
      counts b l = (counts b t * counts c l) / counts c t := by
        apply (eq_div_iff (hc c t).ne').mpr
        exact h b c l t
      _ = _ := by ring

lemma exists_third [Fintype S] [DecidableEq S] (hS : 3 ≤ Fintype.card S)
    (b c : S) : ∃ a : S, a ≠ b ∧ a ≠ c := by
  by_contra hn
  have hall (a : S) : a = b ∨ a = c := by
    by_cases hb : a = b
    · exact Or.inl hb
    by_cases hc : a = c
    · exact Or.inr hc
    exact (hn ⟨a, hb, hc⟩).elim
  have hsub : (Finset.univ : Finset S) ⊆ {b, c} := by
    intro a ha
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hall a
  have hh := Finset.card_le_card hsub
  have hp : ({b, c} : Finset S).card ≤ 2 := by
    by_cases hbc : b = c <;> simp [hbc]
  simp only [Finset.card_univ] at hh
  omega

theorem balanced_implies_rank_one [Fintype S] [DecidableEq S]
    (hS : 3 ≤ Fintype.card S) (counts : S → L → ℝ) (lengths : L → ℝ)
    (hc : ∀ a l, 0 < counts a l) (hk : ∀ l, 0 < lengths l)
    (h : BalancedCounts counts lengths) : RankOneCounts counts := by
  intro b c l t
  by_cases hbc : b = c
  · subst c; ring
  obtain ⟨a, hab, hac⟩ := exists_third hS b c
  have hp := equal_profiles_give_row_proportionality counts lengths hc hk
    a b c (h a b c hab hac hbc)
  rw [hp l, hp t]
  ring

theorem rank_one_iff_separable [Nonempty S] (counts : S → L → ℝ)
    (hc : ∀ a l, 0 < counts a l) :
    RankOneCounts counts ↔ SeparableCounts counts := by
  classical
  constructor
  · intro h
    let a : S := Classical.choice inferInstance
    let t : L := Classical.choice inferInstance
    refine ⟨(fun b => counts b t), (fun l => counts a l / counts a t),
      (fun b => hc b t), (fun l => div_pos (hc a l) (hc a t)), ?_⟩
    intro b l
    rw [← mul_div_assoc]
    exact (eq_div_iff (hc a t).ne').mpr (h b a l t)
  · rintro ⟨u, v, hu, hv, h⟩
    intro a b l t
    simp only [h]
    ring

theorem balance_characterization [Fintype S] [DecidableEq S] [Nonempty S]
    (hS : 3 ≤ Fintype.card S) (counts : S → L → ℝ) (lengths : L → ℝ)
    (hc : ∀ a l, 0 < counts a l) (hk : ∀ l, 0 < lengths l) :
    BalancedCounts counts lengths ↔ SeparableCounts counts := by
  rw [← rank_one_iff_separable counts hc]
  exact ⟨balanced_implies_rank_one hS counts lengths hc hk,
    rank_one_implies_balanced counts lengths hc⟩

theorem universal_count_characterization [Fintype S] [DecidableEq S] [Nonempty S]
    (hS : 3 ≤ Fintype.card S) (counts : S → L → ℝ) (lengths : L → ℝ)
    (hc : ∀ a l, 0 < counts a l) (hk : ∀ l, 0 < lengths l) :
    (∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      UniversallyPreserves (pairWeights counts lengths hc hk a b)
        (pairWeights counts lengths hc hk a c)) ↔ SeparableCounts counts := by
  have he : (∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      UniversallyPreserves (pairWeights counts lengths hc hk a b)
        (pairWeights counts lengths hc hk a c)) ↔ BalancedCounts counts lengths := by
    simp only [universal_preservation_iff, pairWeights, BalancedCounts]
  rw [he, balance_characterization hS counts lengths hc hk]

end MultiplicityBalance
