module

public import HammingPartitions.Masks

@[expose] public noncomputable section

namespace HammingPartitions

variable {m n e k r : ℕ}

open Classical

/-- Event probability over independent uniform colors for fixed origins. -/
private def colorProb (o : Fin n → Option (Fin e)) (C : Column n r → Prop) : ℝ :=
  mass (fun _ : Colors e r => (Fintype.card (Colors e r) : ℝ)⁻¹) (fun c => C (c ∘ o))

private lemma colorProb_nonneg (o : Fin n → Option (Fin e)) (C : Column n r → Prop) :
    0 ≤ colorProb o C := by
  apply Finset.sum_nonneg
  intro c _
  split <;> positivity

private lemma colorProb_total (o : Fin n → Option (Fin e)) (hr : 2 ≤ r) :
    colorProb o (fun _ : Column n r => True) = 1 := by
  have : Nonempty (Colors e r) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hc : (Fintype.card (Colors e r) : ℝ) ≠ 0 := by positivity
  simp only [colorProb, mass, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ hc]

private lemma event_sum {α : Type} [Fintype α] (q : α → ℝ) (C : α → Prop) :
    mass q C = ∑ a, q a * (if C a then 1 else 0) := by
  simp [mass, mul_ite]

/-- The column law averages color probabilities over masks. -/
private lemma mask_average (path : Paths n e) (u : Fin e → ℝ) (C : Column n r → Prop) :
    mass (columnLaw path u r) C =
      ∑ b, maskMass u b * colorProb (origin path b) C := by
  rw [event_sum]
  unfold columnLaw
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum]
  congr 1
  unfold colorProb mass
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp [mul_ite]

private lemma column_law (path : Paths n e) {u : Fin e → ℝ}
    (hb : law (maskMass u)) (hr : 2 ≤ r) : law (columnLaw path u r) := by
  constructor
  · intro x
    apply Finset.sum_nonneg
    intro b _
    exact mul_nonneg (hb.1 b) (colorProb_nonneg (origin path b) (fun z => z = x))
  · have h := mask_average path u (fun _ : Column n r => True)
    simp_rw [colorProb_total _ hr, mul_one] at h
    simpa [mass, hb.2] using h

private lemma color_reindex (o : Fin n → Option (Fin e)) (C D : Column n r → Prop)
    (π : Equiv.Perm (Colors e r)) (h : ∀ c, C (π c ∘ o) ↔ D (c ∘ o)) :
    colorProb o C = colorProb o D := by
  unfold colorProb mass
  rw [← Equiv.sum_comp π]
  apply Finset.sum_congr rfl
  intro c _
  simp only [h c]

/-- Applying the same permutation to every origin relabels the whole column. -/
private lemma column_symmetric (path : Paths n e) (u : Fin e → ℝ) (r : ℕ) :
    symmetric (columnLaw path u r) := by
  intro σ x
  unfold columnLaw
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  let o := origin path b
  change colorProb o (fun z => z = σ ∘ x) = colorProb o (fun z => z = x)
  apply color_reindex _ _ _ (Equiv.piCongrRight (fun _ => σ))
  intro c
  constructor
  · intro h
    funext i
    exact σ.injective (congrFun h i)
  · intro h
    funext i
    exact congrArg σ (congrFun h i)

private lemma same_past {order : Fin m → Fin n} {i : Fin m} {y : Column m r}
    {x z : Column n r} (he : ∀ j, j < i → x (order j) = z (order j)) :
    past order i y x ↔ past order i y z := by
  constructor
  · exact fun h j hj => (he j hj).symm.trans (h j hj)
  · exact fun h j hj => (he j hj).trans (h j hj)

/-- A change of color at a new origin leaves every earlier observation fixed. -/
private lemma swap_letter (o : Fin n → Option (Fin e)) (order : Fin m → Fin n)
    (i : Fin m) (y : Column m r) (a d : Fin r)
    (hnew : ∀ j, j < i → o (order j) ≠ o (order i)) :
    colorProb o (fun x => past order i y x ∧ x (order i) = a) =
      colorProb o (fun x => past order i y x ∧ x (order i) = d) := by
  let τ : Option (Fin e) → Equiv.Perm (Fin r) := fun z =>
    if z = o (order i) then Equiv.swap a d else Equiv.refl _
  let π : Equiv.Perm (Colors e r) := Equiv.piCongrRight τ
  apply color_reindex _ _ _ π
  intro c
  apply and_congr
  · apply same_past
    intro j hj
    change τ (o (order j)) (c (o (order j))) = c (o (order j))
    simp [τ, hnew j hj]
  · change τ (o (order i)) (c (o (order i))) = a ↔ c (o (order i)) = d
    have hd : τ (o (order i)) d = a := by simp [τ]
    rw [← hd, Equiv.apply_eq_iff_eq]

private lemma uniform_letter (o : Fin n → Option (Fin e)) (order : Fin m → Fin n)
    (i : Fin m) (y : Column m r) (a : Fin r)
    (hnew : ∀ j, j < i → o (order j) ≠ o (order i)) :
    (r : ℝ) * colorProb o (fun x => past order i y x ∧ x (order i) = a) =
      colorProb o (past order i y) := by
  calc
    _ = ∑ _ : Fin r, colorProb o (fun x => past order i y x ∧ x (order i) = a) := by simp
    _ = ∑ d : Fin r, colorProb o (fun x => past order i y x ∧ x (order i) = d) := by
      exact Finset.sum_congr rfl (fun d _ => swap_letter o order i y a d hnew)
    _ = colorProb o (past order i y) := by
      unfold colorProb mass
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : past order i y (c ∘ o) <;> simp [h]

/-- The earlier observations depend only on the mask off the fresh segment. -/
private lemma past_complement {path : Paths n e} {order : Fin m → Fin n}
    {i : Fin m} {A : List (Fin e)}
    (hdis : ∀ j, j < i → ∀ a ∈ A, a ∉ path (order j))
    (y : Column m r) (b c : Mask e) (he : ∀ a ∉ A.toFinset, b a = c a) :
    colorProb (origin path b) (past order i y) = colorProb (origin path c) (past order i y) := by
  have ho (j) (hj : j < i) : origin path b (order j) = origin path c (order j) := by
    apply List.find?_congr rfl
    intro a ha
    exact he a (fun h => hdis j hj a (List.mem_toFinset.mp h) ha)
  unfold colorProb mass
  apply Finset.sum_congr rfl
  intro z _
  have hp : past order i y (z ∘ origin path b) ↔ past order i y (z ∘ origin path c) :=
    same_past (fun j hj => congrArg z (ho j hj))
  simp only [hp]

/-- A mark in the initial segment makes its first marked edge the new origin. -/
private lemma fresh_origin {path : Paths n e} {order : Fin m → Fin n}
    {i : Fin m} {A B : List (Fin e)} (hpath : path (order i) = A ++ B)
    (hdis : ∀ j, j < i → ∀ a ∈ A, a ∉ path (order j))
    (b : Mask e) (h : ¬ ∀ a ∈ A.toFinset, b a = false) :
    ∀ j, j < i → origin path b (order j) ≠ origin path b (order i) := by
  have hmark : A.find? b ≠ none := by simpa using h
  cases ha : A.find? b with
  | none => exact (hmark ha).elim
  | some a =>
    have hi : origin path b (order i) = some a := by simp [origin, hpath, ha]
    intro j hj he
    exact hdis j hj a (List.mem_of_find?_eq_some ha) (List.mem_of_find?_eq_some (he.trans hi))

/-- A fresh path segment supplies a uniform lower bound for each conditional letter mass. Paper `lem:tree`. -/
theorem symmetric_tree (path : Paths n e) (u : Fin e → ℝ)
    (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1) (hr : 2 ≤ r)
    (order : Fin m → Fin n) (τ : ℝ) (hf : freshPaths path u order τ) :
    law (columnLaw path u r) ∧ symmetric (columnLaw path u r) ∧
      freshLaw (columnLaw path u r) order (τ / r) := by
  obtain ⟨hb, hind⟩ := mask_independence u hu
  refine ⟨column_law path hb hr, column_symmetric path u r, ?_⟩
  intro i y a
  obtain ⟨A, B, hpath, hdis, hτ⟩ := hf i
  let P : Mask e → ℝ := fun b => colorProb (origin path b) (past order i y)
  let Q : Mask e → ℝ := fun b =>
    colorProb (origin path b) (fun x => past order i y x ∧ x (order i) = a)
  have hP : 0 ≤ ∑ b, maskMass u b * P b :=
    Finset.sum_nonneg (fun b _ => mul_nonneg (hb.1 b) (colorProb_nonneg _ _))
  have hprod := hind A.toFinset P (past_complement hdis y)
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  rw [mask_average, mask_average, div_mul_eq_mul_div, div_le_iff₀ hrpos]
  change τ * (∑ b, maskMass u b * P b) ≤ (∑ b, maskMass u b * Q b) * (r : ℝ)
  refine (mul_le_mul_of_nonneg_right hτ hP).trans ?_
  rw [sub_mul, one_mul, ← hprod, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro b _
  by_cases h : ∀ j ∈ A.toFinset, b j = false
  · rw [ite_eq_left h, sub_self]
    exact mul_nonneg (mul_nonneg (hb.1 b) (colorProb_nonneg _ _)) hrpos.le
  · have hnew := fresh_origin hpath hdis b h
    have heq : (r : ℝ) * Q b = P b := uniform_letter _ order i y a hnew
    rw [ite_eq_right h, sub_zero, mul_assoc, mul_comm (Q b), heq]

end HammingPartitions
