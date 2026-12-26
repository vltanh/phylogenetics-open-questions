import SparseCompatibility.Defs

namespace SparseCompatibility

open scoped BigOperators

variable {Ω I A : Type*} [Fintype Ω] [Fintype I] [Fintype A]

theorem mass_congr (w : Ω → ℝ) {P Q : Ω → Prop}
    (h : ∀ ω, P ω ↔ Q ω) : mass w P = mass w Q := by
  classical
  unfold mass
  apply Finset.sum_congr rfl
  intro ω _
  simp only [h ω]

theorem mass_mono (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : mass w P ≤ mass w Q := by
  classical
  apply Finset.sum_le_sum
  intro ω _
  by_cases hp : P ω
  · simp [hp, h ω hp]
  · by_cases hq : Q ω <;> simp [hp, hq, hw ω]

theorem mass_or_le (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (P Q : Ω → Prop) : mass w (fun ω => P ω ∨ Q ω) ≤ mass w P + mass w Q := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hp : P ω <;> by_cases hq : Q ω <;> simp [hp, hq, hw ω]

theorem mass_exists_le_sum {B : Type*} (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (s : Finset B) (P : B → Ω → Prop) :
    mass w (fun ω => ∃ b ∈ s, P b ω) ≤ ∑ b ∈ s, mass w (P b) := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : ∃ b ∈ s, P b ω
  · rw [if_pos h]
    obtain ⟨b, hb, hP⟩ := h
    have hn : ∀ c ∈ s, 0 ≤ (if P c ω then w ω else 0) := by
      intro c _
      split_ifs <;> first | exact hw ω | exact le_rfl
    simpa [hP] using (Finset.single_le_sum hn hb)
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun _ _ => by
      split_ifs <;> first | exact hw ω | exact le_rfl)

theorem iidWeight_nonneg (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (z : I → A) : 0 ≤ iidWeight p z := by
  exact Finset.prod_nonneg (fun i _ => hp (z i))

open Classical in
theorem cylinder_mass [DecidableEq I] (p : A → ℝ)
    (hp : ∑ a, p a = 1) (S : Finset I) (P : A → Prop) :
    mass (iidWeight p) (fun z : I → A => ∀ i ∈ S, P (z i)) =
      (∑ a, if P a then p a else 0) ^ S.card := by
  classical
  let g : I → A → ℝ := fun i a =>
    if i ∈ S then (if P a then p a else 0) else p a
  have pointwise (z : I → A) :
      (if ∀ i ∈ S, P (z i) then iidWeight p z else 0) = ∏ i, g i (z i) := by
    by_cases h : ∀ i ∈ S, P (z i)
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [g, hi, h]
    · rw [if_neg h]
      push_neg at h
      obtain ⟨i, hi, hP⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hi, hP])
  unfold mass
  have productForm : (∑ z : I → A, ∏ i, g i (z i)) =
      ∑ z : I → A, (if ∀ i ∈ S, P (z i) then iidWeight p z else 0) := by
    apply Finset.sum_congr rfl
    intro z _
    exact (pointwise z).symm
  trans (∑ z : I → A, ∏ i, g i (z i))
  · rw [productForm]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : ∀ i ∈ S, P (z i) <;> simp [h]
  rw [← Fintype.prod_sum]
  have one_coordinate (i : I) :
      (∑ a, g i a) = if i ∈ S then (∑ a, if P a then p a else 0) else 1 := by
    by_cases hi : i ∈ S <;> simp [g, hi, hp]
  simp_rw [one_coordinate]
  rw [Finset.prod_ite_mem_eq]
  simp

theorem iid_total_mass [DecidableEq I] (p : A → ℝ)
    (hp : ∑ a, p a = 1) : mass (iidWeight p) (fun _ : I → A => True) = 1 := by
  simpa using cylinder_mass p hp (∅ : Finset I) (fun _ => True)

theorem equal_cylinder_mass [DecidableEq I] (p : A → ℝ)
    (hp : ∑ a, p a = 1) (S : Finset I) (a : A) :
    mass (iidWeight p) (fun z : I → A => ∀ i ∈ S, z i = a) = (p a) ^ S.card := by
  classical
  simpa using cylinder_mass p hp S (fun b => b = a)

theorem unequal_cylinder_mass [DecidableEq I] (p : A → ℝ)
    (hp : ∑ a, p a = 1) (S : Finset I) (a : A) :
    mass (iidWeight p) (fun z : I → A => ∀ i ∈ S, z i ≠ a) = (1 - p a) ^ S.card := by
  classical
  rw [cylinder_mass p hp S (fun b => b ≠ a)]
  have hsum : (∑ b, if b ≠ a then p b else 0) + p a = 1 := by
    calc
      _ = (∑ b, if b ≠ a then p b else 0) +
          (∑ b, if b = a then p b else 0) := by simp
      _ = ∑ b, ((if b ≠ a then p b else 0) + (if b = a then p b else 0)) :=
        (Finset.sum_add_distrib).symm
      _ = ∑ b, p b := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases h : b = a <;> simp [h]
      _ = 1 := hp
  have : (∑ b, if b ≠ a then p b else 0) = 1 - p a := by linarith
  rw [← this]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  by_cases he : b = a <;> simp [he]

theorem coordinate_le_one (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (a : A) : p a ≤ 1 := by
  rw [← hp1]
  exact Finset.single_le_sum (fun b _ => hp0 b) (Finset.mem_univ a)

theorem cubic_mass_bound (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (bad : Finset A) (y : ℝ)
    (hy : 0 ≤ y) (hbad : ∀ a ∈ bad, p a ≤ y) :
    (∑ a ∈ bad, (p a) ^ 3) ≤ y ^ 2 := by
  classical
  have hsum : (∑ a ∈ bad, p a) ≤ 1 := by
    rw [← hp1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
      (fun a _ _ => hp0 a)
  calc
    (∑ a ∈ bad, (p a) ^ 3) ≤ ∑ a ∈ bad, p a * y ^ 2 := by
      apply Finset.sum_le_sum
      intro a ha
      have hsq : (p a) ^ 2 ≤ y ^ 2 := by
        exact pow_le_pow_left₀ (hp0 a) (hbad a ha) 2
      have hm := mul_le_mul_of_nonneg_left hsq (hp0 a)
      nlinarith
    _ = (∑ a ∈ bad, p a) * y ^ 2 := by rw [Finset.sum_mul]
    _ ≤ 1 * y ^ 2 := mul_le_mul_of_nonneg_right hsum (sq_nonneg y)
    _ = y ^ 2 := by ring

end SparseCompatibility
