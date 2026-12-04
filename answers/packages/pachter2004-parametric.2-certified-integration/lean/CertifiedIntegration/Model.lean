import CertifiedIntegration.Defs

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory

namespace CertifiedIntegration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem product_replace (p : ι → ℝ) (j : ι) (v : ℝ) :
    (∏ k, if k = j then v else p k) = v * ∏ k ∈ Finset.univ.erase j, p k := by
  classical
  calc
    (∏ k, if k = j then v else p k) =
        (if j = j then v else p j) *
          ∏ k ∈ Finset.univ.erase j, (if k = j then v else p k) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
    _ = v * ∏ k ∈ Finset.univ.erase j, p k := by
      simp only [if_pos rfl]
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      exact if_neg (Finset.mem_erase.mp hk).1

theorem exponent_bounds (i j k : ι) : exponent i j k ≤ 2 := by
  unfold exponent
  split_ifs <;> omega

theorem exponent_degree (i j : ι) : (∑ k, exponent i j k) = Fintype.card ι := by
  classical
  have hzero : (∑ k : ι, if k = j then (0 : ℕ) else 1) =
      (Finset.univ.erase j).card := by
    calc
      (∑ k : ι, if k = j then (0 : ℕ) else 1) =
          (if j = j then 0 else 1) +
            ∑ k ∈ Finset.univ.erase j, (if k = j then 0 else 1) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
      _ = (Finset.univ.erase j).card := by
        simp only [ite_true, zero_add]
        calc
          (∑ k ∈ Finset.univ.erase j, if k = j then (0 : ℕ) else 1) =
              ∑ _k ∈ Finset.univ.erase j, (1 : ℕ) := by
            apply Finset.sum_congr rfl
            intro k hk
            exact if_neg (Finset.mem_erase.mp hk).1
          _ = (Finset.univ.erase j).card := by simp
  simp only [exponent, Finset.sum_add_distrib]
  rw [hzero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.card_erase_add_one (Finset.mem_univ j)

theorem replacement_monomial (p : ι → ℝ) (i j : ι) :
    (∏ k, p k ^ exponent i j k) = replacement p i j := by
  classical
  have hpoint (k : ι) : p k ^ exponent i j k =
      (if k = j then 1 else p k) * (if k = i then p k else 1) := by
    unfold exponent
    split_ifs <;> simp [pow_two]
  simp_rw [hpoint]
  rw [Finset.prod_mul_distrib, product_replace p j 1]
  simp [replacement, mul_comm]

theorem baseline_factor (p : ι → ℝ) (j : ι) :
    baseline p = p j * ∏ k ∈ Finset.univ.erase j, p k := by
  exact (Finset.mul_prod_erase Finset.univ p (Finset.mem_univ j)).symm

theorem replacement_le_iff (p : ι → ℝ) (hp : ∀ k, 0 < p k) (i j : ι) :
    replacement p i j ≤ baseline p ↔ p i ≤ p j := by
  have hprod : 0 < ∏ k ∈ Finset.univ.erase j, p k :=
    Finset.prod_pos (fun k _ => hp k)
  rw [replacement, baseline_factor p j]
  exact mul_le_mul_iff_left₀ hprod

theorem likelihood_sum (E : Finset (ι × ι)) (p : ι → ℝ)
    (h : Explanation E) : (∑ y : ι → Bool, likelihood E p h y) = 1 := by
  classical
  have hsum (k : ι) : (∑ b : Bool, bernoulliMass (slotParameter E p h k) b) = 1 := by
    simp only [Fintype.sum_bool, bernoulliMass, if_true, if_false]
    ring
  unfold likelihood
  rw [← Fintype.prod_sum]
  simp_rw [hsum]
  simp

theorem joint_nonnegative (E : Finset (ι × ι)) (p : ι → ℝ)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (h : Explanation E) (y : ι → Bool) :
    0 ≤ joint E p h y := by
  have hs (k : ι) : 0 ≤ slotParameter E p h k ∧ slotParameter E p h k ≤ 1 := by
    cases h with
    | none => exact hp k
    | some e =>
        simp only [slotParameter]
        split_ifs
        · exact hp e.val.1
        · exact hp k
  unfold joint likelihood
  apply div_nonneg
  · apply Finset.prod_nonneg
    intro k _
    cases hy : y k <;> simp [bernoulliMass, hy, (hs k).1, sub_nonneg.mpr (hs k).2]
  · positivity

theorem joint_normalized (E : Finset (ι × ι)) (p : ι → ℝ) :
    (∑ h : Explanation E, ∑ y : ι → Bool, joint E p h y) = 1 := by
  classical
  simp_rw [joint, ← Finset.sum_div, likelihood_sum]
  have hden : (E.card : ℝ) + 1 ≠ 0 := by positivity
  simp [Explanation, div_eq_mul_inv, hden]

theorem baseline_score (E : Finset (ι × ι)) (p : ι → ℝ) :
    joint E p none allSuccess = baseline p / ((E.card : ℝ) + 1) := by
  simp [joint, likelihood, slotParameter, allSuccess, bernoulliMass, baseline]

theorem rival_score (E : Finset (ι × ι)) (p : ι → ℝ) (e : {e : ι × ι // e ∈ E}) :
    joint E p (some e) allSuccess =
      replacement p e.val.1 e.val.2 / ((E.card : ℝ) + 1) := by
  simp only [joint, likelihood, allSuccess, bernoulliMass, slotParameter, if_true]
  rw [product_replace]
  rfl

theorem map_iff_order (E : Finset (ι × ι)) (p : ι → ℝ) (hp : ∀ k, 0 < p k) :
    SelectedMAP E p ↔ OrderEvent E p := by
  have hden : 0 < (E.card : ℝ) + 1 := by positivity
  constructor
  · intro h e he
    have hscore := h (some ⟨e, he⟩)
    rw [rival_score, baseline_score, div_le_div_iff_of_pos_right hden] at hscore
    exact (replacement_le_iff p hp e.1 e.2).mp hscore
  · intro h state
    cases state with
    | none => exact le_rfl
    | some e =>
        rw [rival_score, baseline_score, div_le_div_iff_of_pos_right hden]
        exact (replacement_le_iff p hp e.val.1 e.val.2).mpr (h e.val e.property)

theorem all_success_positive (E : Finset (ι × ι)) (p : ι → ℝ)
    (hp : ∀ k, 0 < p k) (h : Explanation E) :
    0 < joint E p h allSuccess := by
  have hs (k : ι) : 0 < slotParameter E p h k := by
    cases h with
    | none => exact hp k
    | some e =>
        simp only [slotParameter]
        split_ifs
        · exact hp e.val.1
        · exact hp k
  unfold joint likelihood
  apply div_pos
  · apply Finset.prod_pos
    intro k _
    simpa [bernoulliMass, allSuccess] using hs k
  · positivity

theorem evidence_positive (E : Finset (ι × ι)) (p : ι → ℝ)
    (hp : ∀ k, 0 < p k) : 0 < evidenceProbability E p := by
  apply Finset.sum_pos'
  · intro h _
    exact (all_success_positive E p hp h).le
  · exact ⟨none, Finset.mem_univ _, all_success_positive E p hp none⟩

theorem posterior_positive (E : Finset (ι × ι)) (p : ι → ℝ)
    (hp : ∀ k, 0 < p k) (h : Explanation E) : 0 < posterior E p h := by
  exact div_pos (all_success_positive E p hp h) (evidence_positive E p hp)

theorem posterior_normalized (E : Finset (ι × ι)) (p : ι → ℝ)
    (hp : ∀ k, 0 < p k) : (∑ h : Explanation E, posterior E p h) = 1 := by
  unfold posterior
  rw [← Finset.sum_div]
  change evidenceProbability E p / evidenceProbability E p = 1
  exact div_self (ne_of_gt (evidence_positive E p hp))

theorem posterior_map_iff (E : Finset (ι × ι)) (p : ι → ℝ)
    (hp : ∀ k, 0 < p k) :
    (∀ h : Explanation E, posterior E p h ≤ posterior E p none) ↔ OrderEvent E p := by
  have he := evidence_positive E p hp
  simp only [posterior, div_le_div_iff_of_pos_right he]
  exact map_iff_order E p hp

theorem tropical_cone_iff (E : Finset (ι × ι)) (w : ι → ℝ) :
    TropicalSelected E w ↔ ∀ e ∈ E, w e.2 ≤ w e.1 := by
  have hfactor (j : ι) : tropicalBase w = w j + ∑ k ∈ Finset.univ.erase j, w k :=
    (Finset.add_sum_erase Finset.univ w (Finset.mem_univ j)).symm
  constructor
  · intro h e he
    have hcost := h e he
    rw [hfactor e.2, tropicalRival] at hcost
    exact (add_le_add_iff_right _).mp hcost
  · intro h e he
    rw [hfactor e.2, tropicalRival]
    exact add_le_add_left (h e he) _

end CertifiedIntegration
