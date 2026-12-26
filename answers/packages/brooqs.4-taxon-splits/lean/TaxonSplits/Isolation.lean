module

public import TaxonSplits.Expansion

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

lemma counts (s : Split n) : 2 ≤ s.val.card ∧ 2 ≤ (opposite s).card ∧
    s.val.card + (opposite s).card = n := by
  have hs := s.property
  rw [opposite,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

/-- `thm:approx` The same split weight factor works for all balances. -/
theorem edge_distance_identity {n : ℕ} (s : Split n) (i j : Fin n) (h : i ≠ j) :
    -coefficient s i j = leafOffset s i + leafOffset s j +
      κ n * (if splitType s i j then 0 else 1) := by
  obtain ⟨ha,hb,hc⟩ := counts s
  have hn : 2 ≤ n := by omega
  have hh : (s.val.card : ℝ) + (opposite s).card = n := by exact_mod_cast hc
  by_cases hi : i ∈ s.val <;> by_cases hj : j ∈ s.val <;>
    simp [coefficient,h,hi,hj,leafOffset,splitType,κ,Nat.cast_choose_two,
      Nat.cast_sub (by omega : 1 ≤ s.val.card),
      Nat.cast_sub (by omega : 1 ≤ (opposite s).card),
      Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_sub hn,← hh] <;> ring

lemma index_upper (P Q : Distance n) (s : Split n)
    (p q E : ℝ) (hE : 0 ≤ E) (hP : IsIndex P s p) (hQ : IsIndex Q s q)
    (herror : ∀ i j, |P i j - Q i j| ≤ E) :
    p ≤ q + 2*E := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,he⟩ := hQ.2
  refine (hP.1 a ha b hb c hc d hd).trans ?_
  rw [← he]
  have h (i j) := abs_le.mp (herror i j)
  unfold fourPoint
  have h₁ := le_max_left (Q a c + Q b d) (Q a d + Q b c)
  have h₂ := le_max_right (Q a c + Q b d) (Q a d + Q b c)
  generalize max (Q a c + Q b d) (Q a d + Q b c) = m at *
  have h₃ := le_max_right 0 (m - Q a b - Q c d)
  have h₄ := le_max_left 0 (m - Q a b - Q c d)
  apply div_le_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
  apply max_le
  · linarith
  rcases max_choice (P a c + P b d) (P a d + P b c) with e|e <;>
    rw [e] <;> linarith [h a b,h c d,h a c,h b d,h a d,h b c]

/-- `thm:recover` Entrywise perturbations move each isolation index by at most twice the radius. -/
theorem isolation_lipschitz {n : ℕ} (P Q : Distance n) (s : Split n)
    (p q E : ℝ) (hE : 0 ≤ E) (hP : IsIndex P s p) (hQ : IsIndex Q s q)
    (herror : ∀ i j, |P i j - Q i j| ≤ E) :
    |p - q| ≤ 2*E := by
  have h₁ := index_upper P Q s p q E hE hP hQ herror
  have h₂ := index_upper Q P s q p E hE hQ hP fun i j => by
    rw [abs_sub_comm]; exact herror i j
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma use_bound {z : ℕ} (tree : Fin z → Display n) (w : Fin z → ℝ)
    (E : ℝ) (hE : ∀ i j, |MixtureF tree w i j - MixtureLinear tree w i j| ≤ E)
    (obs : Distance n) (r c : ℝ) (hr : 0 ≤ r)
    (hobs : ∀ i j, |obs i j - MixtureF tree w i j| ≤ r)
    (hindex : ∀ s, IsIndex (D (MixtureLinear tree w)) s (weight tree w s))
    (hc : 2*(E+r) ≤ c) (hwmin : ∀ s, 0 < weight tree w s → c < weight tree w s - 2*(E+r)) :
    ∀ s t, IsIndex (D obs) s t → (c < t ↔ 0 < weight tree w s) := by
  intro s t ht
  have he (i j) : |D obs i j - D (MixtureLinear tree w) i j| ≤ E + r := by
    have h₁ := abs_le.mp (hE i j)
    have h₂ := abs_le.mp (hobs i j)
    unfold D
    split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < s.val.card by have := (counts s).1; omega)
  have hn := (abs_nonneg _).trans (he i i)
  have hh := abs_le.mp (isolation_lipschitz _ _ s _ _ _ hn ht (hindex s) he)
  constructor
  · intro h; linarith
  intro h
  linarith [hwmin s h]

/-- `thm:recover` The product bound certifies the signs of the split weights. -/
theorem product_support {n z : ℕ} (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ValidDisplay (tree k))
    (obs : Distance n) (r c : ℝ) (hr : 0 ≤ r)
    (hobs : ∀ i j, |obs i j - MixtureF tree w i j| ≤ r)
    (hindex : ∀ s, IsIndex (D (MixtureLinear tree w)) s (weight tree w s))
    (hc : 2*(productError tree w+r) ≤ c)
    (hwmin : ∀ s, 0 < weight tree w s → c < weight tree w s - 2*(productError tree w+r)) :
    ∀ s t, IsIndex (D obs) s t → (c < t ↔ 0 < weight tree w s) := by
  exact use_bound tree w _ (mixture_product_bound tree w hw ht) obs r c hr hobs hindex hc hwmin

/-- `thm:recover` The circular split isolation identity is an input. -/
theorem threshold_support {n z : ℕ} (hn : 4 ≤ n) (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ValidDisplay (tree k))
    (obs : Distance n) (r c : ℝ) (hr : 0 ≤ r)
    (hobs : ∀ i j, |obs i j - MixtureF tree w i j| ≤ r)
    (hindex : ∀ s, IsIndex (D (MixtureLinear tree w)) s (weight tree w s))
    (hc : 2*(Error tree w+r) ≤ c)
    (hwmin : ∀ s, 0 < weight tree w s → c < weight tree w s - 2*(Error tree w+r)) :
    ∀ s t, IsIndex (D obs) s t → (c < t ↔ 0 < weight tree w s) := by
  exact use_bound tree w _ (mixture_expansion hn tree w hw ht) obs r c hr hobs hindex hc hwmin

end TaxonSplitsProof
