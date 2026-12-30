module

public import RateMoment.Grid

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

variable {I : Type*} [Fintype I]

def toggle (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun b := fun j => if j = i then !(b j) else b j
  invFun b := fun j => if j = i then !(b j) else b j
  left_inv := by intro b; funext j; by_cases h : j = i <;> simp [h]
  right_inv := by intro b; funext j; by_cases h : j = i <;> simp [h]

theorem signed_toggle (δ : ℝ) (v : I → ℝ) (b : I → Bool) (i : I) (hi : v i = 0) :
    signed δ v (toggle i b) = -signed δ v b := by
  unfold signed
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => signWeight _ δ (v j) (b j)) (Finset.mem_univ i)]
  have he : signWeight (Fintype.card I) δ (v i) (toggle i b i) =
      -signWeight (Fintype.card I) δ (v i) (b i) := by
    cases hb : b i <;> simp [signWeight, toggle, hi, hb]
  rw [he, neg_mul]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  simp [toggle, (Finset.mem_erase.mp hj).1]

theorem signed_cancel [DecidableEq I] (δ : ℝ) (v : I → ℝ) (i : I) (hi : v i = 0)
    (g : (I → Bool) → ℝ) (hg : ∀ b, g (toggle i b) = g b) :
    ∑ b, signed δ v b * g b = 0 := by
  have h : (∑ b, signed δ v b * g b) = ∑ b, -(signed δ v b * g b) := by
    apply Fintype.sum_equiv (toggle i)
    intro b
    rw [signed_toggle _ _ _ _ hi, hg, neg_mul, neg_neg]
  rw [Finset.sum_neg_distrib] at h
  linarith

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [Fintype J] in
theorem unused_axis {n d : ℕ} (hn : n ≤ d) (p : Fin n → Axes d J) :
    ∃ i : Fin (d+1), ∀ j, p j ≠ Sum.inl i := by
  by_contra! h
  have hs : Finset.univ.image (Sum.inl (β := J) : Fin (d+1) → Axes d J) ⊆
      Finset.univ.image p := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j, hj⟩ := h k
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  have hc := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
  omega

/-- `lem:mask` The signed product cancels every supplied moment. -/
theorem signed_moment (δ : ℝ) (v : J → ℝ) (j : J) {d n : ℕ} (hn : n ≤ d) :
    moment (contrastWeight d δ v j) (gridRate δ) n = 0 := by
  let f (b : Axes d J → Bool) (i : Axes d J) := stepRate (Fintype.card (Axes d J)) δ (b i)
  have expand (b : Axes d J → Bool) : gridRate δ b ^ n =
      ∑ p : Fin n → Axes d J, ∏ i, f b (p i) := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => Axes d J) (fun _ => f b)]
    simp [f, gridRate]
  simp only [moment, average, expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p _
  obtain ⟨i, hi⟩ := unused_axis hn p
  refine signed_cancel δ (omitNode d v j) (.inl i) rfl (fun b => ∏ k, f b (p k)) ?_
  intro b
  apply Finset.prod_congr rfl
  intro k _
  simp [f, toggle, hi]

theorem signed_factor [DecidableEq I] (δ u : ℝ) (v : I → ℝ) :
    laplace (signed δ v) (gridRate δ) u =
      ∏ i, ∑ b, signWeight (Fintype.card I) δ (v i) b *
        Real.exp (-u * stepRate (Fintype.card I) δ b) := by
  rw [Fintype.prod_sum]
  simp only [laplace, signed, gridRate, average, Finset.mul_sum, Real.exp_sum,
    Finset.prod_mul_distrib]

theorem factor_zero {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (u v : ℝ) :
    (∑ b, signWeight n δ v b * Real.exp (-u * stepRate n δ b)) = 0 ↔ u = v := by
  rw [Fintype.sum_bool]
  simp only [signWeight, ite_true, Bool.false_eq_true, ite_false, neg_mul,
    ← Real.exp_add]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← sub_eq_add_neg, sub_eq_zero, Real.exp_injective.eq_iff]
  simp only [stepRate, letter, ite_true, Bool.false_eq_true, ite_false]
  field_simp
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (ne_of_gt hδ)
    linarith
  · intro h
    rw [h]
    ring

/-- `lem:mask` Its own node response is nonzero. -/
theorem response_nonzero (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (v : J → ℝ)
    (hv : ∀ i, 0 < v i) (hi : Function.Injective v) (j : J) :
    response d δ v j ≠ 0 := by
  unfold response contrastWeight
  rw [signed_factor]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [Ne, factor_zero Fintype.card_pos hδ]
  rcases i with i | i
  · exact (hv j).ne'
  · by_cases h : i = j
    · simpa [omitNode,h] using (hv j).ne'
    · simp [omitNode, h, hi.ne (Ne.symm h)]

/-- `lem:mask` The signed product kills each other transform. -/
theorem response_off (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (v : J → ℝ)
    {i j : J} (h : i ≠ j) :
    laplace (contrastWeight d δ v j) (gridRate δ) (v i) = 0 := by
  unfold contrastWeight
  rw [signed_factor]
  apply Finset.prod_eq_zero (Finset.mem_univ (.inr i))
  rw [factor_zero Fintype.card_pos hδ]
  simp [omitNode,h]

end RateMoment
