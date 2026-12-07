module

public import LikelihoodRefinement.Defs

public section

namespace LikelihoodRefinement

/-- The symmetric transition weights starting at a fixed state sum to one. -/
theorem sum_transition {r : ℕ} (q : ℝ) (a : Fin r) :
    (∑ b : Fin r, transition q a b) = 1 := by
  have h : ∀ b : Fin r, transition q a b = q + if a = b then 1 - r * q else 0 := by
    intro b
    by_cases hab : a = b <;> simp [transition, hab] ; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Each entry is nonnegative in the admissible transition interval. -/
theorem transition_nonneg {r : ℕ} (hr : 0 < r) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / (r : ℝ)) (a b : Fin r) :
    0 ≤ transition q a b := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h := (le_div_iff₀ hr').mp hq
  by_cases hab : a = b
  · simp only [transition, ite_eq_left hab]
    linarith
  · simpa [transition, hab] using hq0

/-- The conditional pruning probability of an entirely unobserved branch is one. -/
theorem unobserved_branch {X : Type} {r : ℕ} (q : ℕ → ℝ)
    (b : Branch X) (e : ℕ) (a : Fin r) :
    pruningBranch q (fun _ => none) b e a = 1 := by
  induction b generalizing e a with
  | tip taxon => rfl
  | fork left right hleft hright =>
    simp only [pruningBranch, hleft, hright, mul_one, sum_transition]

/-- The score identity implies independent-set extraction by deleting edge endpoints. -/
theorem independent_set_of_score_identity {n : ℕ} (G : Finset (Fin n × Fin n))
    (choice : Fin n → Resolution)
    (score : sparseScore G choice + (selected choice).card =
      sparseBaseline G + (activeEdges G choice).card) :
    ∃ S : Finset (Fin n), independentIn G S ∧ sparseBaseline G ≤ sparseScore G choice + S.card := by
  classical
  let selectedEdges := G.filter fun e => e.1 ∈ selected choice ∧ e.2 ∈ selected choice
  let removed := selectedEdges.image Prod.fst
  let retained := selected choice \ removed
  have hsubset : selectedEdges ⊆ activeEdges G choice := by
    intro e he
    obtain ⟨heG, h₁, h₂⟩ := Finset.mem_filter.mp he
    have hB₁ := (Finset.mem_filter.mp h₁).2
    have hB₂ := (Finset.mem_filter.mp h₂).2
    exact Finset.mem_filter.mpr ⟨heG, by simp [hB₁, hB₂]⟩
  have hremoved : removed.card ≤ (activeEdges G choice).card :=
    le_trans Finset.card_image_le (Finset.card_le_card hsubset)
  refine ⟨retained, ?_, ?_⟩
  · intro e he h
    obtain ⟨h₁, hnot⟩ := Finset.mem_sdiff.mp h.1
    have h₂ := (Finset.mem_sdiff.mp h.2).1
    have he' : e ∈ selectedEdges := Finset.mem_filter.mpr ⟨he, h₁, h₂⟩
    exact hnot (Finset.mem_image_of_mem Prod.fst he')
  · have hretained : (selected choice).card ≤ retained.card + removed.card :=
      Finset.card_le_card_sdiff_add_card
    omega

/-- An independent set realizes its exact score deficit when the score identity holds. -/
theorem realize_independent_set_of_score_identity {n : ℕ} (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (hind : independentIn G S)
    (score : ∀ choice, sparseScore G choice + (selected choice).card =
      sparseBaseline G + (activeEdges G choice).card) :
    ∃ choice : Fin n → Resolution, sparseScore G choice + S.card = sparseBaseline G := by
  classical
  let choice : Fin n → Resolution := fun i => if i ∈ S then .B else .A
  have hselected : selected choice = S := by
    ext i
    simp [selected, choice]
  have hactive : activeEdges G choice = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro e he h
    have h₁ : e.1 ∈ S := by
      by_contra hnot
      exact h.1 (by simp [choice, hnot])
    have h₂ : e.2 ∈ S := by
      by_contra hnot
      exact h.2 (by simp [choice, hnot])
    exact hind e he ⟨h₁, h₂⟩
  exact ⟨choice, by simpa [hselected, hactive] using score choice⟩

/-- The short-probability bounds separate any two strictly ordered parsimony scores. -/
theorem short_order_of_bounds {r B s t : ℕ} (hr : 2 ≤ r) (hB : 0 < B) (hst : s < t)
    {x y : ℝ}
    (hx : (1 / 2) * (shortProbability r B) ^ s ≤ x)
    (hy : y ≤ (2 * (r : ℝ)) ^ B * (shortProbability r B) ^ t) :
    y < x := by
  let a : ℝ := (2 * (r : ℝ)) ^ B
  let eps : ℝ := shortProbability r B
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have ha : 1 ≤ a := one_le_pow₀ (by linarith)
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hden : 0 < 8 * (r : ℝ) * B := by positivity
  have heps : 0 < eps := by unfold eps shortProbability; positivity
  have haeps : a * eps = (8 * (r : ℝ) * B)⁻¹ := by
    unfold eps shortProbability
    change a * (8 * (r : ℝ) * B * a)⁻¹ = _
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hapos.ne', one_mul]
  have hhalf : a * eps < 1 / 2 := by
    rw [haeps, inv_eq_one_div, div_lt_iff₀ hden]
    nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) - 2 by linarith)
      (show 0 ≤ (B : ℝ) - 1 by linarith)]
  have heps1 : eps ≤ 1 := by
    have h := le_mul_of_one_le_left heps.le ha
    linarith
  calc
    y ≤ a * eps ^ t := hy
    _ ≤ a * eps ^ (s + 1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one heps.le heps1 hst) hapos.le
    _ = (a * eps) * eps ^ s := by rw [pow_succ]; ring
    _ < (1 / 2) * eps ^ s := mul_lt_mul_of_pos_right hhalf (pow_pos heps _)
    _ ≤ x := hx

end LikelihoodRefinement
