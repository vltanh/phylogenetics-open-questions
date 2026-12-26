module

public import ColumnNormalization.Defs

@[expose] public noncomputable section
open scoped BigOperators Classical

namespace ColumnNormalization

variable {α β : Type*}

@[simp] theorem wordWeight_nil (w : α → ℝ) : wordWeight w [] = 1 := rfl

@[simp] theorem wordWeight_cons (w : α → ℝ) (a : α) (xs : List α) :
    wordWeight w (a :: xs) = w a * wordWeight w xs := rfl

theorem wordWeight_append (w : α → ℝ) (xs ys : List α) :
    wordWeight w (xs ++ ys) = wordWeight w xs * wordWeight w ys := by
  simp [wordWeight, List.map_append, List.prod_append]

theorem wordWeight_nonneg (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (xs : List α) :
    0 ≤ wordWeight w xs := by
  induction xs with
  | nil => simp
  | cons a xs ih => exact mul_nonneg (hw a) ih

theorem wordWeight_scale (c : ℝ) (w : α → ℝ) (xs : List α) :
    wordWeight (fun a => c * w a) xs = c ^ xs.length * wordWeight w xs := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [wordWeight_cons, List.length_cons, ih, pow_succ]; ring

/-- The fixed-length sum is over actual ordered words, not a supplied mass certificate. -/
theorem word_sum_length [Fintype α] (C : ℝ) (w : α → ℝ) (n : ℕ) :
    (∑ x : Fin n → α, wordLaw C w (List.ofFn x)) = C * columnMass w ^ n := by
  simp only [wordLaw, wordWeight, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  rw [← Finset.mul_sum, ← Fintype.sum_pow]
  rfl

theorem word_length_hasSum [Fintype α] (C : ℝ) (w : α → ℝ) (n : ℕ) :
    HasSum (fun x : Fin n → α => wordLaw C w (List.ofFn x))
      (C * columnMass w ^ n) := by
  simpa only [word_sum_length] using
    (hasSum_fintype (fun x : Fin n → α => wordLaw C w (List.ofFn x)))

/-- Absolute convergence and total mass for every finite nonnegative column alphabet. -/
theorem word_law_hasSum [Fintype α] (C : ℝ) (hC : 0 ≤ C)
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hT : columnMass w < 1) :
    HasSum (wordLaw C w) (C / (1 - columnMass w)) := by
  have hT0 : 0 ≤ columnMass w := Finset.sum_nonneg (fun a _ => hw a)
  have hg : HasSum (fun n : ℕ => C * columnMass w ^ n)
      (C / (1 - columnMass w)) := by
    simpa only [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hT0 hT).mul_left C
  let f : (Σ n : ℕ, Fin n → α) → ℝ := fun z => wordLaw C w (List.ofFn z.2)
  have hnonneg (z : Σ n : ℕ, Fin n → α) : 0 ≤ f z :=
    mul_nonneg hC (wordWeight_nonneg w hw (List.ofFn z.2))
  have hslice (n : ℕ) :
      HasSum (fun x : Fin n → α => f ⟨n, x⟩) (C * columnMass w ^ n) :=
    word_length_hasSum C w n
  have hs : Summable f := by
    refine (summable_sigma_of_nonneg hnonneg).2 ⟨fun n => (hslice n).summable, ?_⟩
    simpa only [(hslice _).tsum_eq] using hg.summable
  have hh : HasSum f (C / (1 - columnMass w)) := hg.sigma_of_hasSum hslice hs
  exact (List.equivSigmaTuple (α := α)).symm.hasSum_iff.mp hh

/-- Normalization has one possible constant; convergence is necessary, not assumed. -/
theorem word_law_normalized_iff [Fintype α] (C : ℝ) (hC : 0 < C)
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    HasSum (wordLaw C w) 1 ↔ columnMass w < 1 ∧ C = 1 - columnMass w := by
  constructor
  · intro h
    have hs : HasSum (fun z : Σ n : ℕ, Fin n → α =>
        wordLaw C w (List.ofFn z.2)) 1 :=
      (List.equivSigmaTuple (α := α)).symm.hasSum_iff.mpr h
    have hn := hs.sigma (word_length_hasSum C w)
    have hg : Summable (fun n : ℕ => columnMass w ^ n) :=
      (summable_mul_left_iff (ne_of_gt hC)).mp hn.summable
    have hT : columnMass w < 1 :=
      lt_of_le_of_lt (le_abs_self _) (summable_geometric_iff_norm_lt_one.mp hg)
    have hmass : C / (1 - columnMass w) = 1 :=
      (word_law_hasSum C hC.le w hw hT).unique h
    exact ⟨hT, (div_eq_one_iff_eq (ne_of_gt (sub_pos.mpr hT))).mp hmass⟩
  · rintro ⟨hT, rfl⟩
    simpa only [div_self (ne_of_gt (sub_pos.mpr hT))] using
      word_law_hasSum (1 - columnMass w) (sub_nonneg.mpr hT.le) w hw hT

theorem word_law_not_summable [Fintype α] (C : ℝ) (hC : C ≠ 0)
    (w : α → ℝ) (hT : 1 ≤ columnMass w) :
    ¬Summable (wordLaw C w) := by
  intro h
  have hs : Summable (fun z : Σ n : ℕ, Fin n → α =>
      wordLaw C w (List.ofFn z.2)) :=
    (List.equivSigmaTuple (α := α)).symm.summable_iff.mpr h
  have hn := hs.sigma' (fun n => (word_length_hasSum C w n).summable)
  have hg : Summable (fun n : ℕ => columnMass w ^ n) := by
    apply (summable_mul_left_iff hC).mp
    simpa only [(word_length_hasSum C w _).tsum_eq] using hn
  have ht := summable_geometric_iff_norm_lt_one.mp hg
  exact (not_lt_of_ge hT) (lt_of_le_of_lt (le_abs_self _) ht)

/-- A direct probability law for any finite nonnegative weight vector. This does not assert
that the columns arise from a continuous-time sequence process. -/
theorem activity_normalized [Fintype α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    HasSum (wordLaw (canonicalActivity (columnMass w))
      (fun a => canonicalActivity (columnMass w) * w a)) 1 := by
  let T := columnMass w
  have hT : 0 ≤ T := Finset.sum_nonneg (fun a _ => hw a)
  have hd : 0 < 1 + T := by linarith
  have ha : 0 < canonicalActivity T := one_div_pos.mpr hd
  have hm : columnMass (fun a => canonicalActivity T * w a) =
      canonicalActivity T * T := by simp only [columnMass, ← Finset.mul_sum]; rfl
  apply (word_law_normalized_iff _ ha _ (fun a => mul_nonneg ha.le (hw a))).2
  rw [hm]
  constructor
  · dsimp [canonicalActivity]
    rw [one_div_mul_eq_div]
    apply (div_lt_one hd).mpr
    linarith
  · dsimp [canonicalActivity]
    field_simp [ne_of_gt hd]
    ring

/-- Product-series lemma used for genuinely independent, countably valued gap runs. -/
theorem product_hasSum_nonneg (f : α → ℝ) (g : β → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) {F G : ℝ}
    (hf : HasSum f F) (hg : HasSum g G) :
    HasSum (fun x : α × β => f x.1 * g x.2) (F * G) := by
  apply hf.mul hg
  apply (summable_prod_of_nonneg (fun x => mul_nonneg (hf0 x.1) (hg0 x.2))).2
  refine ⟨fun a => hg.summable.mul_left (f a), ?_⟩
  simpa only [(hg.mul_left _).tsum_eq] using hf.summable.mul_right G

end ColumnNormalization
