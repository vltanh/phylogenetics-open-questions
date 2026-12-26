module
public import SparseQuest.Model

@[expose] public noncomputable section
namespace SparseQuest
open Finset MeasureTheory

theorem transcriptCount {α β γ : Type*} [DecidableEq β]
    (C : Finset γ) (answer : γ → α → β)
    (two : ∀ q, (C.image fun t => answer t q).card ≤ 2)
    (probe : List β → α) (j : ℕ) :
    (C.image fun t => transcript probe (answer t) j).card ≤ 2 ^ j := by
  induction j with
  | zero =>
    simp only [transcript, pow_zero]
    exact card_le_one.mpr fun _ x _ y => by
      obtain ⟨_, _, rfl⟩ := mem_image.mp x
      obtain ⟨_, _, rfl⟩ := mem_image.mp y
      rfl
  | succ j ih =>
    let L := C.image fun t => transcript probe (answer t) j
    let next (xs : List β) := (C.image fun t => answer t (probe xs)).image (fun b => xs ++ [b])
    have sub : (C.image fun t => transcript probe (answer t) (j + 1)) ⊆ L.biUnion next := by
      intro ys hy
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      exact mem_biUnion.mpr ⟨transcript probe (answer t) j, mem_image_of_mem _ ht,
        mem_image_of_mem _ (mem_image_of_mem _ ht)⟩
    calc
      _ ≤ (L.biUnion next).card := card_le_card sub
      _ ≤ ∑ xs ∈ L, (next xs).card := card_biUnion_le
      _ ≤ ∑ _ ∈ L, 2 := sum_le_sum fun xs _ => card_image_le.trans (two (probe xs))
      _ = L.card * 2 := by simp
      _ ≤ 2 ^ (j+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

private lemma successes {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (C : Finset γ) (answer : γ → α → β)
    (two : ∀ q, (C.image fun t => answer t q).card ≤ 2)
    (probe : List β → α) (guess : List β → γ) (j : ℕ) :
    (C.filter fun t => guess (transcript probe (answer t) j) = t).card ≤ 2 ^ j := by
  have sub : (C.filter fun t => guess (transcript probe (answer t) j) = t) ⊆
      (C.image fun t => transcript probe (answer t) j).image guess := by
    intro t h
    obtain ⟨ht, he⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨_, mem_image_of_mem _ ht, he⟩
  exact (card_le_card sub).trans (card_image_le.trans (transcriptCount C answer two probe j))

theorem deterministicLower {α β γ : Type*} [DecidableEq β]
    (C : Finset γ) (answer : γ → α → β)
    (two : ∀ q, (C.image fun t => answer t q).card ≤ 2)
    (k j : ℕ) (size : C.card = 2 ^ k)
    (probe : List β → α) (guess : List β → γ)
    (success : ∀ t ∈ C, guess (transcript probe (answer t) j) = t) : k ≤ j := by
  classical
  have bound := successes C answer two probe guess j
  rw [filter_true_of_mem success, size] at bound
  exact (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp bound

theorem randomizedLower {α β γ Ω : Type*} [DecidableEq β] [MeasurableSpace Ω]
    (C : Finset γ) (answer : γ → α → β)
    (two : ∀ q, (C.image fun t => answer t q).card ≤ 2)
    (k j : ℕ) (size : C.card = 2 ^ k)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (probe : Ω → List β → α) (guess : Ω → List β → γ)
    (events : ∀ t ∈ C, MeasurableSet {ω | guess ω (transcript (probe ω) (answer t) j) = t}) :
    ∃ t ∈ C, μ.real {ω | guess ω (transcript (probe ω) (answer t) j) = t} ≤
      (2 : ℝ) ^ j / 2 ^ k := by
  classical
  let E (t : γ) := {ω | guess ω (transcript (probe ω) (answer t) j) = t}
  let f (t : γ) := (E t).indicator fun _ => (1 : ℝ)
  have int (t : γ) (ht : t ∈ C) : Integrable (f t) μ :=
    (integrable_const _).indicator (events t ht)
  have bound (ω : Ω) : ∑ t ∈ C, f t ω ≤ (2 : ℝ) ^ j := by
    simp only [f, E, Set.indicator_apply, Set.mem_ofPred_eq, ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one]
    exact_mod_cast successes C answer two (probe ω) (guess ω) j
  have total : ∑ t ∈ C, μ.real (E t) ≤ (2 : ℝ) ^ j := by
    calc
      _ = ∫ ω, ∑ t ∈ C, f t ω ∂μ := by
        rw [integral_finsetSum _ int]
        refine sum_congr rfl fun t ht => ?_
        dsimp only [f]
        rw [integral_indicator (events t ht), setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ _ : Ω, (2 : ℝ) ^ j ∂μ :=
        integral_mono (integrable_finsetSum _ int) (integrable_const _) bound
      _ = (2 : ℝ) ^ j := by simp
  have ne : C.Nonempty := card_pos.mp (by rw [size]; positivity)
  by_contra! all
  have lt : (∑ _ ∈ C, (2 : ℝ) ^ j / 2 ^ k) < ∑ t ∈ C, μ.real (E t) :=
    sum_lt_sum_of_nonempty ne all
  rw [sum_const, nsmul_eq_mul, size, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel₀ _ (by positivity)] at lt
  exact total.not_gt lt

end SparseQuest
