import ForestPrior.Defs

namespace ForestPrior

universe u v

variable {Ω : Type u} {A : Type v} [Fintype Ω]

theorem mem_fiber (f : Ω → A) (a : A) (x : Ω) :
    x ∈ fiber f a ↔ f x = a := by
  classical
  simp [fiber]

theorem fiber_count_pos (f : Ω → A) (a : A) (h : ∃ x, f x = a) :
    0 < fiberCount f a := by
  obtain ⟨x, hx⟩ := h
  exact Finset.card_pos.mpr ⟨x, (mem_fiber f a x).2 hx⟩

theorem own_fiber_count_pos (f : Ω → A) (x : Ω) :
    0 < fiberCount f (f x) :=
  fiber_count_pos f (f x) ⟨x, rfl⟩

/-- Division by the actual number of completions gives exactly the prescribed
mass to each nonempty fiber. -/
theorem corrected_fiber_mass (f : Ω → A) (w : A → ℝ) (a : A)
    (ha : ∃ x, f x = a) :
    ∑ x ∈ fiber f a, corrected f w x = w a := by
  classical
  have hc : (fiberCount f a : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (fiber_count_pos f a ha))
  calc
    ∑ x ∈ fiber f a, corrected f w x =
        ∑ _x ∈ fiber f a, w a / (fiberCount f a : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [corrected, (mem_fiber f a x).1 hx]
    _ = (fiberCount f a : ℝ) * (w a / (fiberCount f a : ℝ)) := by
      simp [fiberCount, nsmul_eq_mul]
    _ = w a := by field_simp

theorem corrected_nonnegative (f : Ω → A) (w : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (x : Ω) : 0 ≤ corrected f w x := by
  exact div_nonneg (hw (f x)) (Nat.cast_nonneg _)

/-- The correction is a probability law whenever the target pattern law is.
The graph theorem supplies surjectivity for forests; it is not assumed there. -/
theorem corrected_normalized [Fintype A] (f : Ω → A) (w : A → ℝ)
    (hf : Function.Surjective f) (hw : ∑ a, w a = 1) :
    ∑ x, corrected f w x = 1 := by
  classical
  have hsplit : (∑ a, ∑ x ∈ fiber f a, corrected f w x) =
      ∑ x, corrected f w x := by
    simpa [fiber] using
      (Finset.sum_fiberwise Finset.univ f (corrected f w))
  rw [← hsplit]
  simp_rw [corrected_fiber_mass f w _ (hf _)]
  exact hw

/-- Every statistic of the pattern has the target-law expectation. -/
theorem corrected_expectation [Fintype A] (f : Ω → A) (w g : A → ℝ)
    (hf : Function.Surjective f) :
    ∑ x, corrected f w x * g (f x) = ∑ a, w a * g a := by
  classical
  have hsplit : (∑ a, ∑ x ∈ fiber f a, corrected f w x * g (f x)) =
      ∑ x, corrected f w x * g (f x) := by
    simpa [fiber] using
      (Finset.sum_fiberwise Finset.univ f (fun x => corrected f w x * g (f x)))
  rw [← hsplit]
  apply Finset.sum_congr rfl
  intro a _
  calc
    ∑ x ∈ fiber f a, corrected f w x * g (f x) =
        ∑ x ∈ fiber f a, corrected f w x * g a := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(mem_fiber f a x).1 hx]
    _ = (∑ x ∈ fiber f a, corrected f w x) * g a :=
      (Finset.sum_mul _ _ _).symm
    _ = w a * g a := by rw [corrected_fiber_mass f w a (hf a)]

/-- The finite-fiber correction is the unique law which is constant on each
fiber and has the prescribed total mass on every fiber. -/
theorem corrected_unique (f : Ω → A) (w : A → ℝ) (q : Ω → ℝ)
    (hconst : ∀ x y, f x = f y → q x = q y)
    (hmass : ∀ a, ∑ x ∈ fiber f a, q x = w a) :
    q = corrected f w := by
  classical
  funext x
  have hc : (fiberCount f (f x) : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (own_fiber_count_pos f x))
  have hsum : (fiberCount f (f x) : ℝ) * q x = w (f x) := by
    calc
      (fiberCount f (f x) : ℝ) * q x = ∑ _y ∈ fiber f (f x), q x := by
        simp [fiberCount, nsmul_eq_mul]
      _ = ∑ y ∈ fiber f (f x), q y := by
        apply Finset.sum_congr rfl
        intro y hy
        exact (hconst y x ((mem_fiber f (f x) y).1 hy)).symm
      _ = w (f x) := hmass (f x)
  unfold corrected
  apply (eq_div_iff hc).2
  simpa [mul_comm] using hsum

/-- Without correction, the normalized product mass is multiplied by the
fiber size; this is the exact source of marginal distortion. -/
theorem uncorrected_fiber_mass (f : Ω → A) (w : A → ℝ) (Z : ℝ) (a : A) :
    ∑ x ∈ fiber f a, w (f x) / Z =
      (fiberCount f a : ℝ) * w a / Z := by
  classical
  calc
    ∑ x ∈ fiber f a, w (f x) / Z = ∑ _x ∈ fiber f a, w a / Z := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(mem_fiber f a x).1 hx]
    _ = (fiberCount f a : ℝ) * w a / Z := by
      simp [fiberCount, nsmul_eq_mul, mul_div_assoc]

end ForestPrior
