module

public import ColumnNormalization.WordLaw

@[expose] public noncomputable section
open scoped BigOperators Classical

namespace ColumnNormalization

variable {α : Type*}

@[simp] theorem eraseHidden_nil : eraseHidden ([] : List (Option α)) = [] := rfl

@[simp] theorem eraseHidden_none (xs : List (Option α)) :
    eraseHidden (none :: xs) = eraseHidden xs := rfl

@[simp] theorem eraseHidden_some (a : α) (xs : List (Option α)) :
    eraseHidden (some a :: xs) = a :: eraseHidden xs := rfl

theorem eraseHidden_inflate (xs : List α) (r : GapRuns xs) :
    eraseHidden (inflate xs r) = xs := by
  induction xs with
  | nil =>
      change (List.replicate r (@none α)).reduceOption = []
      exact List.reduceOption_replicate_none
  | cons a xs ih =>
      rcases r with ⟨n, r⟩
      change (List.replicate n none ++ some a :: inflate xs r).reduceOption = a :: xs
      rw [List.reduceOption_append, List.reduceOption_replicate_none,
        List.reduceOption_cons_of_some, List.nil_append]
      exact congrArg (List.cons a) (ih r)

/-- A first visible symbol uniquely separates its leading invisible run. -/
theorem run_prefix_injective (a : α) (n m : ℕ) (u v : List (Option α))
    (h : List.replicate n none ++ some a :: u =
      List.replicate m none ++ some a :: v) : n = m ∧ u = v := by
  induction n generalizing m with
  | zero =>
      cases m with
      | zero => simpa using h
      | succ m => simp [List.replicate_succ] at h
  | succ n ih =>
      cases m with
      | zero => simp [List.replicate_succ] at h
      | succ m =>
          have hh : List.replicate n none ++ some a :: u =
              List.replicate m none ++ some a :: v := by
            simpa only [List.replicate_succ, List.cons_append,
              List.cons.injEq, true_and] using h
          obtain ⟨hn, huv⟩ := ih m hh
          exact ⟨congrArg Nat.succ hn, huv⟩

theorem inflate_injective (xs : List α) : Function.Injective (inflate xs) := by
  induction xs with
  | nil =>
      intro n m h
      change List.replicate n (none : Option α) = List.replicate m none at h
      exact List.length_replicate.symm.trans
        ((congrArg (@List.length (Option α)) h).trans List.length_replicate)
  | cons a xs ih =>
      rintro ⟨n, r⟩ ⟨m, s⟩ h
      obtain ⟨hnm, hrs⟩ := run_prefix_injective a n m _ _ h
      exact Prod.ext hnm (ih hrs)

/-- Every complete ordered history has its own unique sequence of gap runs. -/
theorem inflate_surjective_fiber (xs : List α) (h : List (Option α))
    (he : eraseHidden h = xs) : ∃ r : GapRuns xs, inflate xs r = h := by
  induction xs generalizing h with
  | nil =>
      have he' : h.reduceOption = [] := he
      obtain ⟨n, hn⟩ := (List.reduceOption_eq_nil_iff h).mp he'
      exact ⟨n, hn.symm⟩
  | cons a xs ih =>
      change h.filterMap id = a :: xs at he
      rw [List.filterMap_eq_cons_iff] at he
      obtain ⟨l₁, b, l₂, hh, hl₁, hb, hl₂⟩ := he
      have hb' : b = some a := hb
      have hp : l₁ = List.replicate l₁.length none :=
        List.eq_replicate_of_mem hl₁
      obtain ⟨r, hr⟩ := ih l₂ hl₂
      refine ⟨(l₁.length, r), ?_⟩
      simpa only [inflate, hr, ← hp, ← hb'] using hh.symm

def inflateEquiv (xs : List α) : GapRuns xs ≃ ErasureFiber xs :=
  Equiv.ofBijective (fun r => ⟨inflate xs r, eraseHidden_inflate xs r⟩)
    ⟨fun r s h => inflate_injective xs (congrArg Subtype.val h),
      fun h => by
        obtain ⟨r, hr⟩ := inflate_surjective_fiber xs h.val h.property
        exact ⟨r, Subtype.ext hr⟩⟩

theorem runWeight_nonneg (g : ℝ) (hg : 0 ≤ g) (xs : List α) (r : GapRuns xs) :
    0 ≤ runWeight g xs r := by
  induction xs with
  | nil => simpa only [runWeight] using pow_nonneg hg (r : ℕ)
  | cons a xs ih => exact mul_nonneg (pow_nonneg hg r.1) (ih r.2)

theorem wordWeight_replicate (w : α → ℝ) (n : ℕ) (a : α) :
    wordWeight w (List.replicate n a) = w a ^ n := by
  simp [wordWeight]

theorem wordWeight_inflate (g : ℝ) (v : α → ℝ) (xs : List α) (r : GapRuns xs) :
    wordWeight (augmentedWeight g v) (inflate xs r) =
      wordWeight v xs * runWeight g xs r := by
  induction xs with
  | nil => simpa [inflate, runWeight, augmentedWeight] using
      wordWeight_replicate (augmentedWeight g v) r none
  | cons a xs ih =>
      rcases r with ⟨n, r⟩
      simp only [inflate, wordWeight_append, wordWeight_replicate,
        wordWeight_cons, augmentedWeight, runWeight, ih r]
      ring

theorem gap_runs_hasSum (g : ℝ) (hg0 : 0 ≤ g) (hg1 : g < 1) (xs : List α) :
    HasSum (runWeight g xs) ((1 - g)⁻¹ ^ (xs.length + 1)) := by
  have hg := hasSum_geometric_of_lt_one hg0 hg1
  induction xs with
  | nil =>
      change HasSum (fun n : ℕ => g ^ n) ((1 - g)⁻¹ ^ (([] : List α).length + 1))
      simpa only [List.length_nil, Nat.zero_add, pow_one] using hg
  | cons a xs ih =>
      have hh := product_hasSum_nonneg (fun n : ℕ => g ^ n) (runWeight g xs)
        (pow_nonneg hg0) (runWeight_nonneg g hg0 xs) hg ih
      change HasSum (fun r : ℕ × GapRuns xs => g ^ r.1 * runWeight g xs r.2) _
      simpa only [List.length_cons, pow_succ, mul_comm] using hh

/-- Exact sum over the actual erasure fibre, for every length, including all hidden placements. -/
theorem erased_mass_hasSum (C g : ℝ) (v : α → ℝ)
    (hg0 : 0 ≤ g) (hg1 : g < 1) (xs : List α) :
    HasSum (fun h : ErasureFiber xs => wordLaw C (augmentedWeight g v) h.val)
      (C / (1 - g) ^ (xs.length + 1) * wordWeight v xs) := by
  have hh := (gap_runs_hasSum g hg0 hg1 xs).mul_left (C * wordWeight v xs)
  have hh' : HasSum (fun r : GapRuns xs =>
      wordLaw C (augmentedWeight g v) (inflate xs r))
      (C / (1 - g) ^ (xs.length + 1) * wordWeight v xs) := by
    simpa only [wordLaw, wordWeight_inflate, mul_assoc, div_eq_mul_inv,
      inv_pow, mul_left_comm, mul_comm] using hh
  exact (inflateEquiv xs).hasSum_iff.mp hh'

theorem erased_mass_formula (C g : ℝ) (v : α → ℝ)
    (hg0 : 0 ≤ g) (hg1 : g < 1) (xs : List α) :
    erasedMass C g v xs = C / (1 - g) ^ (xs.length + 1) * wordWeight v xs :=
  (erased_mass_hasSum C g v hg0 hg1 xs).tsum_eq

theorem erased_mass_as_word_law (C g : ℝ) (v : α → ℝ)
    (hg0 : 0 ≤ g) (hg1 : g < 1) :
    erasedMass C g v = wordLaw (C / (1 - g)) (fun a => v a / (1 - g)) := by
  funext xs
  rw [erased_mass_formula C g v hg0 hg1 xs]
  simp only [wordLaw, div_eq_mul_inv]
  have hs := wordWeight_scale ((1 - g)⁻¹) v xs
  rw [show (fun a => v a * (1 - g)⁻¹) =
      (fun a => (1 - g)⁻¹ * v a) by funext a; ring, hs]
  rw [pow_succ, mul_inv_rev, ← inv_pow]
  ring

/-- Erasing invisible columns preserves normalization, with the length-dependent correction. -/
theorem erased_mass_normalized [Fintype α] (g : ℝ) (v : α → ℝ)
    (hg0 : 0 ≤ g) (hv : ∀ a, 0 ≤ v a) (hT : g + columnMass v < 1) :
    HasSum (erasedMass (1 - g - columnMass v) g v) 1 := by
  have hS : 0 ≤ columnMass v := Finset.sum_nonneg (fun a _ => hv a)
  have hg1 : g < 1 := by linarith
  have hd : 0 < 1 - g := sub_pos.mpr hg1
  rw [erased_mass_as_word_law _ g v hg0 hg1]
  have hm : columnMass (fun a => v a / (1 - g)) = columnMass v / (1 - g) := by
    simp only [columnMass, Finset.sum_div]
  apply (word_law_normalized_iff _ (div_pos (by linarith) hd) _
    (fun a => div_nonneg (hv a) hd.le)).2
  rw [hm]
  constructor
  · exact (div_lt_one hd).mpr (by linarith)
  · field_simp [ne_of_gt hd]

/-- Complete normalized repair for arbitrary finite nonnegative raw weights. -/
theorem activity_erased_normalized [Fintype α] (g : ℝ) (v : α → ℝ)
    (hg : 0 ≤ g) (hv : ∀ a, 0 ≤ v a) :
    HasSum (erasedMass (canonicalActivity (g + columnMass v))
      (canonicalActivity (g + columnMass v) * g)
      (fun a => canonicalActivity (g + columnMass v) * v a)) 1 := by
  let S := columnMass v
  let a := canonicalActivity (g + S)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun x _ => hv x)
  have hd : 0 < 1 + (g + S) := by linarith
  have ha : 0 < a := one_div_pos.mpr hd
  have hm : columnMass (fun x => a * v x) = a * S := by
    simp only [columnMass, ← Finset.mul_sum]
    rfl
  have he : a + a * g + a * S = 1 := by
    dsimp [a, canonicalActivity]
    field_simp [ne_of_gt hd]
    ring
  have ht : a * g + columnMass (fun x => a * v x) < 1 := by rw [hm]; linarith
  have hc : 1 - a * g - columnMass (fun x => a * v x) = a := by rw [hm]; linarith
  have hh := erased_mass_normalized (a * g) (fun x => a * v x)
    (mul_nonneg ha.le hg) (fun x => mul_nonneg ha.le (hv x)) ht
  simpa only [hc] using hh

/-- Total mass left by using only one hidden-column denominator. -/
theorem single_factor_total_mass [Fintype α] (g : ℝ) (v : α → ℝ)
    (hg0 : 0 ≤ g) (hv : ∀ a, 0 ≤ v a) (hT : g + columnMass v < 1) :
    HasSum (singleFactorMass (1 - g - columnMass v) g v)
      (1 - g * columnMass v / ((1 - g) * (1 - columnMass v))) := by
  have hS0 : 0 ≤ columnMass v := Finset.sum_nonneg (fun a _ => hv a)
  have hg1 : g < 1 := by linarith
  have hS1 : columnMass v < 1 := by linarith
  have hd : 0 < 1 - g := sub_pos.mpr hg1
  have hc : 0 ≤ (1 - g - columnMass v) / (1 - g) :=
    div_nonneg (by linarith) hd.le
  have hh := word_law_hasSum _ hc v hv hS1
  change HasSum (wordLaw ((1 - g - columnMass v) / (1 - g)) v) _
  convert hh using 1
  field_simp [ne_of_gt hd, ne_of_gt (sub_pos.mpr hS1)]
  ring

theorem single_factor_mass_lt_one [Fintype α] (g : ℝ) (v : α → ℝ)
    (hg : 0 < g) (hv : ∀ a, 0 ≤ v a) (hS : 0 < columnMass v)
    (hT : g + columnMass v < 1) :
    (∑' xs, singleFactorMass (1 - g - columnMass v) g v xs) < 1 := by
  rw [(single_factor_total_mass g v hg.le hv hT).tsum_eq]
  have hdg : 0 < 1 - g := by linarith
  have hds : 0 < 1 - columnMass v := by linarith
  have hp := div_pos (mul_pos hg hS) (mul_pos hdg hds)
  linarith

/-- The single-denominator marginal is correct at all lengths only in the two degenerate cases. -/
theorem single_factor_correct_iff [Fintype α] (C g : ℝ) (hC : 0 < C)
    (hg0 : 0 ≤ g) (hg1 : g < 1) (v : α → ℝ) (_hv : ∀ a, 0 ≤ v a) :
    (∀ xs, erasedMass C g v xs = singleFactorMass C g v xs) ↔
      g = 0 ∨ ∀ a, v a = 0 := by
  constructor
  · intro h
    by_cases hg : g = 0
    · exact Or.inl hg
    · right
      intro a
      have ha := h [a]
      rw [erased_mass_formula C g v hg0 hg1] at ha
      simp only [singleFactorMass, wordWeight_cons, wordWeight_nil,
        mul_one, List.length_singleton] at ha
      have hd : 1 - g ≠ 0 := ne_of_gt (sub_pos.mpr hg1)
      have heq : C * v a * g = 0 := by
        have he : C * v a / (1 - g) ^ 2 = C * v a / (1 - g) := by
          simpa only [Nat.reduceAdd, mul_div_right_comm] using ha
        have hm : C * v a = C * v a * (1 - g) := by
          apply (div_eq_div_iff (pow_ne_zero _ hd) hd).mp at he
          rw [pow_two] at he
          apply (mul_right_cancel₀ hd)
          linear_combination he
        linear_combination hm
      rcases mul_eq_zero.mp heq with hCv | hgz
      · exact (mul_eq_zero.mp hCv).resolve_left (ne_of_gt hC)
      · exact (hg hgz).elim
  · rintro (rfl | hz) xs
    · simp [erased_mass_formula C 0 v (by norm_num) (by norm_num), singleFactorMass]
    · cases xs with
      | nil => simp [erased_mass_formula C g v hg0 hg1, singleFactorMass]
      | cons a xs => simp [erased_mass_formula C g v hg0 hg1, singleFactorMass, hz]

end ColumnNormalization
