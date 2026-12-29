import SparseSPIn.Selector

noncomputable section
open scoped BigOperators Classical

namespace SparseSPIn
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem majority_bound_geometric (r : ℕ) :
    ((2 * r + 1).choose (r + 1) : ℝ) * (1 / 16 : ℝ) ^ (r + 1) ≤
      (1 / 4 : ℝ) ^ r / 16 := by
  have he : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r :=
    Nat.choose_symm_of_eq_add (by omega)
  have hn : (2 * r + 1).choose (r + 1) ≤ 4 ^ r := by
    rw [he]
    exact Nat.choose_middle_le_pow r
  have hr : ((2 * r + 1).choose (r + 1) : ℝ) ≤ (4 : ℝ) ^ r := by exact_mod_cast hn
  calc
    _ ≤ (4 : ℝ) ^ r * (1 / 16 : ℝ) ^ (r + 1) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ = (1 / 4 : ℝ) ^ r / 16 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num [div_eq_mul_inv]

theorem finite_symmetry_separation {β : Type*} [DecidableEq β]
    (p : α → ℝ) (R : β → α → α → Prop) (S : Finset β)
    (hfalse : ∀ i ∈ S, ¬ SymmetricFor (R i) p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ S, ∃ a b, R i a b ∧ 2 * δ < |p a - p b| := by
  classical
  revert hfalse
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨1, by norm_num, by simp⟩
  | @insert i S hi ih =>
    intro hfalse
    have hi_false := hfalse i (Finset.mem_insert_self _ _)
    change ¬ (∀ a b, R i a b → p a = p b) at hi_false
    obtain ⟨a, ha⟩ := not_forall.mp hi_false
    obtain ⟨b, hb⟩ := not_forall.mp ha
    have hab : R i a b ∧ p a ≠ p b := not_imp.mp hb
    have hgap : 0 < |p a - p b| := abs_pos.mpr (sub_ne_zero.mpr hab.2)
    obtain ⟨δ, hδ, hS⟩ := ih (fun j hj => hfalse j (Finset.mem_insert_of_mem hj))
    refine ⟨min δ (|p a - p b| / 4), lt_min hδ (by positivity), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · refine ⟨a, b, hab.1, ?_⟩
      have hle := min_le_right δ (|p a - p b| / 4)
      linarith
    · obtain ⟨c, d, hcd, hgapcd⟩ := hS j hj
      exact ⟨c, d, hcd, lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (min_le_left δ _) (by norm_num)) hgapcd⟩

theorem universal_finite_consistency (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hp0 : ∀ a, 0 ≤ p a) (J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p)
    (hfirst : ∀ i < j, ¬ SymmetricFor (R i) p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M K : ℕ, 0 < M ∧ ∀ N ≥ M, ∀ r ≥ K, ∀ ε : ℝ, 0 < ε →
      (N : ℝ) * ε ^ 2 = 32 →
      ∀ med : Sample (Sample α N) (2 * r + 1) → α → α → ℝ,
        (∀ x, MedianPairs r (fun i => frequency (x i)) (med x)) →
        selectionRisk p N (2 * r + 1) J R hfree med ε j < δ := by
  classical
  obtain ⟨η, hη, hsep⟩ := finite_symmetry_separation p R
    (Finset.univ.filter fun i => i < j)
    (fun i hi => hfirst i (Finset.mem_filter.mp hi).2)
  obtain ⟨M, hM⟩ := exists_nat_gt (32 / η ^ 2)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 4 : ℝ) < 1)
  refine ⟨M + 1, K, by omega, ?_⟩
  intro N hN r hr ε hε hcal med hm
  have hNp : 0 < N := by omega
  have hn : (0 : ℝ) < N := by exact_mod_cast hNp
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast (by omega : M ≤ N)
  have hlarge : 32 < (N : ℝ) * η ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hη)).mp (lt_of_lt_of_le hM hMN)
  have hsquare : ε ^ 2 < η ^ 2 := by
    by_contra hnot
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hnot) (le_of_lt hn)
    rw [hcal] at hm
    exact (not_le_of_gt hlarge) hm
  have hsmall : ε ≤ η := le_of_lt
    ((sq_lt_sq₀ (le_of_lt hε) (le_of_lt hη)).mp hsquare)
  have hgap : ∀ i < j, ∃ a b, R i a b ∧ 2 * ε < |p a - p b| := by
    intro i hi
    obtain ⟨a, b, hab, hgapab⟩ := hsep i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    exact ⟨a, b, hab, lt_of_le_of_lt (by linarith) hgapab⟩
  have hbound := calibrated_selector_error p hp hp0 N hNp r J R hfree med hm ε hε
    (le_of_eq hcal.symm) j htrue hgap
  calc
    selectionRisk p N (2 * r + 1) J R hfree med ε j
        ≤ (1 / 4 : ℝ) ^ r / 16 := le_trans hbound (majority_bound_geometric r)
    _ ≤ (1 / 4 : ℝ) ^ r := by
      have hz : 0 ≤ (1 / 4 : ℝ) ^ r := by positivity
      linarith
    _ ≤ (1 / 4 : ℝ) ^ K := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
    _ < δ := hK

end SparseSPIn
