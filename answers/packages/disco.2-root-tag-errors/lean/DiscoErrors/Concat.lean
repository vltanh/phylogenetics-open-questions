module
public import DiscoErrors.Model

@[expose] public section
namespace DiscoErrors

/-- Cells index a taxon mask and an observed pattern. The mass G is the expected clean
column count per family, while H counts all columns per family. A candidate assigning
zero probability to an observed cell has zero likelihood. -/
theorem concatTransfer {ι : Type*} [Fintype ι] (P Q G H : ι → ℝ) (p u v d : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1) (hP : ∀ i, p ≤ P i)
    (hQ : ∀ i, 0 ≤ Q i ∧ Q i ≤ 1) (hG : ∀ i, 0 ≤ G i) (hu : u < 1)
    (lower : ∀ i, (1-u)*G i ≤ H i) (upper : ∑ i, H i ≤ ∑ i, G i + v)
    (gap : (∀ i, 0 < G i → 0 < Q i) →
      d ≤ ∑ i, G i * (Real.log (P i) - Real.log (Q i)))
    (margin : (u * ∑ i, G i + v) * Real.log (1/p) < (1-u)*d) :
    (∃ i, 0 < H i ∧ Q i = 0) ∨
      ∑ i, H i * Real.log (Q i) < ∑ i, H i * Real.log (P i) := by
  by_cases rejected : ∃ i, 0 < H i ∧ Q i = 0
  · exact Or.inl rejected
  right
  have step := sub_pos.mpr hu
  have hq (i : ι) (hi : 0 < H i) : 0 < Q i :=
    lt_of_le_of_ne (hQ i).1 fun h => rejected ⟨i, hi, h.symm⟩
  have hg := gap fun i hi => hq i ((mul_pos step hi).trans_le (lower i))
  have hlog : 0 ≤ Real.log (1/p) := Real.log_nonneg ((one_le_div hp).mpr hp1)
  have cell (i : ι) : (H i - (1-u)*G i) * (Real.log (Q i) - Real.log (P i)) ≤
      (H i - (1-u)*G i) * Real.log (1/p) := by
    by_cases hi : 0 < H i
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (lower i))
      rw [← Real.log_div (hq i hi).ne' (hp.trans_le (hP i)).ne']
      apply Real.log_le_log (div_pos (hq i hi) (hp.trans_le (hP i)))
      exact div_le_div₀ (by norm_num) (hQ i).2 hp (hP i)
    · have heq := le_antisymm ((le_of_not_gt hi).trans (mul_nonneg step.le (hG i))) (lower i)
      rw [sub_eq_zero.mpr heq, zero_mul, zero_mul]
  have bound : (∑ i, (H i - (1-u)*G i) * (Real.log (Q i) - Real.log (P i))) <
      (1-u) * ∑ i, G i * (Real.log (P i) - Real.log (Q i)) := by
    apply lt_of_le_of_lt (Finset.sum_le_sum fun i _ => cell i)
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_right (by linarith : (∑ i, H i) -
      (1-u)*(∑ i, G i) ≤ u*(∑ i, G i) + v) hlog).trans_lt
        (margin.trans_le (mul_le_mul_of_nonneg_left hg step.le))
  simp only [sub_mul, mul_sub, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at bound
  linarith

private lemma concatLogBound (t : ℝ) (ht : 0 < t) :
    (t-1)*(5*t+1)/(2*t*(t+2)) ≤ Real.log t := by
  let f := fun x : ℝ => Real.log x - (x-1)*(5*x+1)/(2*x*(x+2))
  let g := fun x : ℝ => (x-1)^3 / (x^2*(x+2)^2)
  have der (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    have dx : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
    have hden : 0 < 2*x*(x+2) := by positivity
    have hd := (Real.hasDerivAt_log hx.ne').sub
      (((dx.sub_const 1).mul ((dx.const_mul 5).add_const 1)).div
        ((dx.const_mul 2).mul (dx.add_const 2)) hden.ne')
    convert hd using 1
    dsimp [g]
    field_simp
    ring
  have hcont : ContinuousOn f (Set.Ioi 0) :=
    fun x hx => (der x hx).continuousAt.continuousWithinAt
  have h1 : f 1 = 0 := by simp [f]
  apply sub_nonneg.mp
  change 0 ≤ f t
  rw [← h1]
  rcases le_total t 1 with h | h
  · have hsub : Set.Icc t 1 ⊆ Set.Ioi 0 := fun _ h' => ht.trans_le h'.1
    have anti : AntitoneOn f (Set.Icc t 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hcont.mono hsub)
        (f' := g) (fun x hx => (der x (hsub (interior_subset hx))).hasDerivWithinAt)
      intro x hx
      have hle := sub_nonpos.mpr (interior_subset hx).2
      exact div_nonpos_of_nonpos_of_nonneg
        (by rw [show (x-1)^3 = (x-1)^2 * (x-1) by ring]
            exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact anti ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  · have hsub : Set.Icc 1 t ⊆ Set.Ioi 0 := fun _ h' => zero_lt_one.trans_le h'.1
    have mono : MonotoneOn f (Set.Icc 1 t) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hcont.mono hsub)
        (f' := g) (fun x hx => (der x (hsub (interior_subset hx))).hasDerivWithinAt)
      intro x hx
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr (interior_subset hx).1) _)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact mono ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h

private lemma concatPointwise (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    |p - q|^2 / (2 * (p + 2*q) / 3) ≤ p*(Real.log p - Real.log q) - p + q := by
  have h := mul_le_mul_of_nonneg_left (concatLogBound (p/q) (div_pos hp hq)) hp.le
  rw [Real.log_div hp.ne' hq.ne'] at h
  rw [sq_abs]
  calc
    _ = p*((p/q-1)*(5*(p/q)+1)/(2*(p/q)*(p/q+2))) - p + q := by
      field_simp
      ring
    _ ≤ _ := by linarith

/-- Pinsker's inequality for positive pattern distributions with natural logarithms. -/
theorem concatPinsker {ι : Type*} [Fintype ι] (P Q : ι → ℝ)
    (hp : ∀ i, 0 < P i) (hq : ∀ i, 0 < Q i)
    (sp : ∑ i, P i = 1) (sq : ∑ i, Q i = 1) :
    (∑ i, |P i - Q i|)^2 / 2 ≤ ∑ i, P i * (Real.log (P i) - Real.log (Q i)) := by
  have hl := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun i => |P i - Q i|)
    (g := fun i => 2 * (P i + 2 * Q i) / 3)
    (fun i _ => by have := hp i; have := hq i; positivity)
  have sw : ∑ i, 2 * (P i + 2 * Q i) / 3 = 2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sp, sq]
    norm_num
  rw [sw] at hl
  have hc := hl.trans (Finset.sum_le_sum fun i _ => concatPointwise _ _ (hp i) (hq i))
  rwa [Finset.sum_add_distrib, Finset.sum_sub_distrib, sp, sq, sub_add_cancel] at hc

/-- On every mask in C the observed marginal distributions separate by at least D
in ℓ¹ distance. The remaining masks contribute nonnegative expected log ratios. -/
theorem concatSeparation {κ : Type*} [Fintype κ] {ι : κ → Type*} [∀ j, Fintype (ι j)]
    (P Q : ∀ j, ι j → ℝ) (G : κ → ℝ) (C : Finset κ) (D : ℝ)
    (hp : ∀ j i, 0 < P j i) (sp : ∀ j, ∑ i, P j i = 1) (sq : ∀ j, ∑ i, Q j i = 1)
    (hG : ∀ j, 0 ≤ G j) (hD : 0 ≤ D)
    (sep : ∀ j ∈ C, D ≤ ∑ i, |P j i - Q j i|)
    (hq : ∀ z : Σ j, ι j, 0 < G z.1 * P z.1 z.2 → 0 < Q z.1 z.2) :
    (∑ j ∈ C, G j) * (D^2/2) ≤ ∑ z : Σ j, ι j, G z.1 * P z.1 z.2 *
      (Real.log (P z.1 z.2) - Real.log (Q z.1 z.2)) := by
  have oneMask (j : κ) :
      G j * ((∑ i, |P j i - Q j i|)^2/2) ≤
      ∑ i, G j * P j i * (Real.log (P j i) - Real.log (Q j i)) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    rcases (hG j).eq_or_lt with hj | hj
    · simp [← hj]
    have pos (i : ι j) : 0 < Q j i := hq ⟨j, i⟩ (mul_pos hj (hp j i))
    exact mul_le_mul_of_nonneg_left (concatPinsker _ _ (hp j) pos (sp j) (sq j)) hj.le
  rw [Fintype.sum_sigma, Finset.sum_mul]
  apply le_trans _ (Finset.sum_le_sum fun j _ => oneMask j)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
    (fun j _ _ => mul_nonneg (hG j) (div_nonneg (sq_nonneg _) (by norm_num))))
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hD (sep j hj) 2) (by norm_num)) (hG j)

end DiscoErrors
