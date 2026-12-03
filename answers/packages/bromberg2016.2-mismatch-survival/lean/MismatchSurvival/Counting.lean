module

public import MismatchSurvival.Assembly

@[expose] public section

open scoped BigOperators

namespace MismatchSurvival

/- The masked-word counting algorithm is established prior work (Kuksa et al.,
2008; GaKCo, 2017). These declarations verify its exact use for the present
fixed-universe survival statistic. No novelty is claimed for the recurrence. -/

-- BEGIN COUNTING DEFINITIONS
def wordMismatch {α : Type*} [DecidableEq α] {k : ℕ}
    (x y : Fin k → α) : Finset (Fin k) :=
  Finset.univ.filter fun i => x i ≠ y i

def erasedWord {α : Type*} {k : ℕ} (E : Finset (Fin k))
    (x : Fin k → α) : Fin k → Option α :=
  fun i => if i ∈ E then none else some (x i)

noncomputable def projectionStatistic {α ι : Type*} [DecidableEq α]
    {k : ℕ} (U : Finset ι) (x y : ι → Fin k → α) (j : ℕ) : ℕ := by
  classical
  exact ∑ E ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
    ∑ u ∈ U, if erasedWord E (x u) = erasedWord E (y u) then 1 else 0

def distanceHistogram {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (d : ℕ) : ℕ :=
  ∑ u ∈ U, if (wordMismatch (x u) (y u)).card = d then 1 else 0

def finiteWordSurvival {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (r : ℕ) : ℕ :=
  ∑ u ∈ U, if (wordMismatch (x u) (y u)).card ≤ r then 1 else 0

def recoverProfile (k : ℕ) (A : ℕ → ℕ) (d : ℕ) : ℕ :=
  A d - ∑ h : Fin d, (k - h.val).choose (d - h.val) * recoverProfile k A h.val
termination_by d
decreasing_by omega

noncomputable def recoveredSurvival {α ι : Type*} [DecidableEq α]
    {k : ℕ} (U : Finset ι) (x y : ι → Fin k → α) (r : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (r + 1), recoverProfile k (projectionStatistic U x y) d

noncomputable def bucketCount {ι β : Type*} (U : Finset ι) (key : ι → β) (b : β) : ℕ := by
  classical
  exact ∑ i ∈ U, if key i = b then 1 else 0

noncomputable def bucketDot {ι κ β : Type*}
    (U : Finset ι) (V : Finset κ) (f : ι → β) (g : κ → β) : ℕ := by
  classical
  exact ∑ b ∈ U.image f ∪ V.image g, bucketCount U f b * bucketCount V g b
-- END COUNTING DEFINITIONS

theorem erased_word_eq_iff {α : Type*} [DecidableEq α] {k : ℕ}
    (E : Finset (Fin k)) (x y : Fin k → α) :
    erasedWord E x = erasedWord E y ↔ wordMismatch x y ⊆ E := by
  constructor
  · intro h i hi
    have hne : x i ≠ y i := (Finset.mem_filter.mp hi).2
    by_contra hin
    have he := congrFun h i
    simp only [erasedWord, hin, if_false, Option.some.injEq] at he
    exact hne he
  · intro h
    funext i
    by_cases hi : i ∈ E
    · simp [erasedWord, hi]
    · have he : x i = y i := by
        by_contra hne
        exact hi (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      simp [erasedWord, hi, he]

theorem projection_multiplicity {α : Type*} [DecidableEq α] {k : ℕ}
    (x y : Fin k → α) (j : ℕ) :
    (∑ E ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
      if erasedWord E x = erasedWord E y then 1 else 0) =
    if (wordMismatch x y).card ≤ j then
      (k - (wordMismatch x y).card).choose (j - (wordMismatch x y).card) else 0 := by
  classical
  simp_rw [erased_word_eq_iff]
  have hs : wordMismatch x y ⊆ (Finset.univ : Finset (Fin k)) := Finset.subset_univ _
  have hcount : (∑ E ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
      if wordMismatch x y ⊆ E then 1 else 0) =
      (((Finset.univ : Finset (Fin k)).powersetCard j).filter
        (fun E => wordMismatch x y ⊆ E)).card := by
    simp [Finset.sum_filter]
  rw [hcount]
  by_cases hj : (wordMismatch x y).card ≤ j
  · rw [if_pos hj, Finset.card_filter_powersetCard_subset _ _ _ hs hj]
    simp
  · rw [if_neg hj]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro E hE
    have hd := Finset.card_le_card (Finset.mem_filter.mp hE).2
    have he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).2
    omega

theorem projection_statistics {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (j : ℕ) :
    projectionStatistic U x y j =
      ∑ d ∈ Finset.range (j + 1), (k - d).choose (j - d) * distanceHistogram U x y d := by
  classical
  calc
    _ = ∑ u ∈ U, ∑ E ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
          if erasedWord E (x u) = erasedWord E (y u) then 1 else 0 := by
      unfold projectionStatistic
      rw [Finset.sum_comm]
    _ = ∑ u ∈ U, ∑ d ∈ Finset.range (j + 1),
          (k - d).choose (j - d) *
            (if (wordMismatch (x u) (y u)).card = d then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [projection_multiplicity]
      simp only [mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
    _ = _ := by
      unfold distanceHistogram
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]

theorem projection_last {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (j : ℕ) :
    projectionStatistic U x y j =
      (∑ d ∈ Finset.range j, (k - d).choose (j - d) * distanceHistogram U x y d) +
        distanceHistogram U x y j := by
  rw [projection_statistics, Finset.sum_range_succ]
  simp

theorem triangular_profile_recovery {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (d : ℕ) :
    recoverProfile k (projectionStatistic U x y) d = distanceHistogram U x y d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rw [recoverProfile]
    have hsum : (∑ h : Fin d, (k - h.val).choose (d - h.val) *
        recoverProfile k (projectionStatistic U x y) h.val) =
        ∑ h ∈ Finset.range d, (k - h).choose (d - h) * distanceHistogram U x y h := by
      calc
        _ = ∑ h : Fin d, (k - h.val).choose (d - h.val) *
              distanceHistogram U x y h.val := by
          apply Finset.sum_congr rfl
          intro h hh
          rw [ih h.val h.isLt]
        _ = _ := Fin.sum_univ_eq_sum_range
          (fun h : ℕ => (k - h).choose (d - h) * distanceHistogram U x y h) d
    rw [hsum, projection_last]
    omega

theorem survival_histogram_sum {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (r : ℕ) :
    finiteWordSurvival U x y r =
      ∑ d ∈ Finset.range (r + 1), distanceHistogram U x y d := by
  classical
  unfold finiteWordSurvival distanceHistogram
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

theorem counted_survival_correct {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (r : ℕ) :
    recoveredSurvival U x y r = finiteWordSurvival U x y r := by
  unfold recoveredSurvival
  simp_rw [triangular_profile_recovery]
  exact (survival_histogram_sum U x y r).symm

theorem bucket_dot_correct {ι κ β : Type*} [DecidableEq β]
    (U : Finset ι) (V : Finset κ) (f : ι → β) (g : κ → β) :
    bucketDot U V f g = ∑ i ∈ U, ∑ j ∈ V, if f i = g j then 1 else 0 := by
  classical
  unfold bucketDot bucketCount
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hmem : f i ∈ U.image f ∪ V.image g :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  simp [eq_comm]
  intro hU _
  exact (hU i hi rfl).elim

theorem projection_buckets {α ι κ : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (V : Finset κ) (x : ι → Fin k → α) (y : κ → Fin k → α)
    (j : ℕ) :
    projectionStatistic (U ×ˢ V) (fun u => x u.1) (fun u => y u.2) j =
      ∑ E ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
        bucketDot U V (fun i => erasedWord E (x i)) (fun i => erasedWord E (y i)) := by
  classical
  unfold projectionStatistic
  apply Finset.sum_congr rfl
  intro E hE
  rw [bucket_dot_correct, Finset.sum_product]

theorem word_mismatch_coordinates {α : Type*} [DecidableEq α] {k : ℕ}
    (x y : Fin k → α) (baseMatches : ℕ → Bool)
    (hmatch : ∀ i : Fin k, baseMatches i.val = decide (x i = y i)) :
    (wordMismatch x y).map ⟨Fin.val, Fin.val_injective⟩ = mismatchSet baseMatches k := by
  ext i
  simp only [Finset.mem_map, wordMismatch, Finset.mem_filter, Finset.mem_univ,
    true_and, mismatchSet, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.isLt, by simpa [hmatch j] using hj⟩
  · rintro ⟨hi, hm⟩
    refine ⟨⟨i, hi⟩, ?_, rfl⟩
    simpa [hmatch ⟨i, hi⟩] using hm

theorem counted_survival_matches {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (baseMatches : ι → ℕ → Bool) (r : ℕ)
    (hmatch : ∀ u ∈ U, ∀ i : Fin k, baseMatches u i.val = decide (x u i = y u i)) :
    (recoveredSurvival U x y r : ℝ) = ∑ u ∈ U, wordSurvives r k (baseMatches u) := by
  rw [counted_survival_correct]
  unfold finiteWordSurvival
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hc := congrArg Finset.card (word_mismatch_coordinates (x u) (y u) (baseMatches u)
    (hmatch u hu))
  simp only [Finset.card_map] at hc
  simp only [wordSurvives, hc]
  split_ifs <;> simp

theorem counted_expected_survival {α Ω ι : Type*} [DecidableEq α] {k : ℕ}
    (outcomes : Finset Ω) (U : Finset ι) (prob : Ω → ℝ)
    (x y : Ω → ι → Fin k → α) (baseMatches : Ω → ι → ℕ → Bool) (r : ℕ)
    (hmatch : ∀ ω ∈ outcomes, ∀ u ∈ U, ∀ i : Fin k,
      baseMatches ω u i.val = decide (x ω u i = y ω u i)) :
    (∑ ω ∈ outcomes, prob ω * (recoveredSurvival U (x ω) (y ω) r : ℝ)) =
      ∑ ω ∈ outcomes, prob ω * ∑ u ∈ U, wordSurvives r k (baseMatches ω u) := by
  apply Finset.sum_congr rfl
  intro ω hω
  rw [counted_survival_matches U (x ω) (y ω) (baseMatches ω) r (hmatch ω hω)]

theorem counted_transform_matches {α Ω ι : Type*} [DecidableEq α]
    (outcomes : Finset Ω) (U : Finset ι) (prob : Ω → ℝ)
    (x y : (k : ℕ) → Ω → ι → Fin k → α)
    (baseMatches : Ω → ι → ℕ → Bool) (r n K : ℕ) (q : ℝ) (hK : n + r + 2 ≤ K)
    (hmatch : ∀ k, k ≤ K → ∀ ω ∈ outcomes, ∀ u ∈ U, ∀ i : Fin k,
      baseMatches ω u i.val = decide (x k ω u i = y k ω u i)) :
    transformedBins r q
      (fun k => ∑ ω ∈ outcomes, prob ω * (recoveredSurvival U (x k ω) (y k ω) r : ℝ)) n =
    transformedBins r q
      (fun k => ∑ ω ∈ outcomes, prob ω * ∑ u ∈ U, wordSurvives r k (baseMatches ω u)) n := by
  have hb (k : ℕ) (hk : k ≤ K) : (∑ ω ∈ outcomes,
      prob ω * (recoveredSurvival U (x k ω) (y k ω) r : ℝ)) =
      (∑ ω ∈ outcomes, prob ω * ∑ u ∈ U, wordSurvives r k (baseMatches ω u)) :=
    counted_expected_survival outcomes U prob (x k) (y k) baseMatches r (hmatch k hk)
  unfold transformedBins normalizedBins
  dsimp only
  rw [hb (n + 1 + r) (by omega), hb (n + 1 + r + 1) (by omega),
    hb (n + r) (by omega), hb (n + r + 1) (by omega)]

end MismatchSurvival
