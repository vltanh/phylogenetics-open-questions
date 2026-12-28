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

/-- Total weight of a reported pattern under an existing finite model. -/
noncomputable def baseMass (f : Ω → A) (b : Ω → ℝ) (a : A) : ℝ :=
  ∑ x ∈ fiber f a, b x

/-- Replace the pattern marginal while retaining the conditional law. -/
noncomputable def recalibrate (f : Ω → A) (b : Ω → ℝ) (w : A → ℝ) (x : Ω) : ℝ :=
  b x * (w (f x) / baseMass f b (f x))

theorem recalibrate_nonnegative (f : Ω → A) (b : Ω → ℝ) (w : A → ℝ)
    (hb : ∀ x, 0 ≤ b x) (hw : ∀ a, 0 ≤ w a) (x : Ω) :
    0 ≤ recalibrate f b w x :=
  mul_nonneg (hb x) (div_nonneg (hw _) (Finset.sum_nonneg fun y _ => hb y))

theorem recalibrate_law_iff (f : Ω → A) (b : Ω → ℝ) (w : A → ℝ) :
    (∀ a, baseMass f (recalibrate f b w) a = w a) ↔
    (∀ a, baseMass f b a = 0 → w a = 0) := by
  have factor (a : A) :
      baseMass f (recalibrate f b w) a = baseMass f b a * (w a / baseMass f b a) := by
    unfold baseMass
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [recalibrate, baseMass, (mem_fiber f a x).mp hx]
  constructor
  · intro h a hz
    rw [← h a, factor, hz, zero_mul]
  · intro h a
    rw [factor]
    by_cases hz : baseMass f b a = 0
    · rw [h a hz, zero_div, mul_zero]
    · field_simp

theorem recalibrate_normalized [Fintype A] (f : Ω → A) (b : Ω → ℝ) (w : A → ℝ)
    (support : ∀ a, baseMass f b a = 0 → w a = 0) (hw : ∑ a, w a = 1) :
    ∑ x, recalibrate f b w x = 1 := by
  classical
  have split : (∑ a, baseMass f (recalibrate f b w) a) =
      ∑ x, recalibrate f b w x := by
    simpa [baseMass, fiber] using
      (Finset.sum_fiberwise Finset.univ f (recalibrate f b w))
  rw [← split]
  simp_rw [(recalibrate_law_iff f b w).mpr support]
  exact hw

theorem recalibrate_unique (f : Ω → A) (b : Ω → ℝ) (w r : A → ℝ)
    (hb : ∀ x, 0 ≤ b x)
    (h : ∀ a, baseMass f (fun x => b x * r (f x)) a = w a) :
    (fun x => b x * r (f x)) = recalibrate f b w := by
  funext x
  change b x * r (f x) = b x * (w (f x) / baseMass f b (f x))
  by_cases hx : b x = 0
  · simp [hx]
  have hpos : 0 < baseMass f b (f x) :=
    Finset.sum_pos' (fun y _ => hb y)
      ⟨x, (mem_fiber f (f x) x).mpr rfl, lt_of_le_of_ne (hb x) (Ne.symm hx)⟩
  have hfactor : baseMass f b (f x) * r (f x) = w (f x) := by
    rw [← h (f x)]
    unfold baseMass
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y hy
    change b y * r (f x) = b y * r (f y)
    rw [(mem_fiber f (f x) y).mp hy]
  rw [← hfactor]
  field_simp

end ForestPrior
