module

public import IndependentSwitching.Kernel

@[expose] public section

noncomputable section
open scoped BigOperators
open Matrix

namespace IndependentSwitching

variable {S F A : Type*} [Fintype S] [Fintype F] [Fintype A]

@[simp] theorem uniformWeight_mul_card [Nonempty S] :
    uniformWeight S * (Fintype.card S : ℝ) = 1 := by
  apply inv_mul_cancel₀
  exact ne_of_gt (by exact_mod_cast Fintype.card_pos)

theorem uniformWeight_prod : uniformWeight (S × F) = uniformWeight S * uniformWeight F := by
  simp [uniformWeight, Fintype.card_prod, _root_.mul_inv_rev, mul_comm]

omit [Fintype S] in
@[simp] theorem averageFast_one [Nonempty F] :
    averageFast (1 : S × F → ℝ) = 1 := by
  funext s
  simp [averageFast]

/-- A fresh uniform coordinate disappears from the transition after averaging. -/
theorem transition_averageFast
    (M : Model (S × F) A) (N : Model S A)
    (hP : ∀ s f t g, M.transition (s,f) (t,g) =
      N.transition s t * uniformWeight F) (v : S × F → ℝ) (s : S) (f : F) :
    (M.transition *ᵥ v) (s,f) = (N.transition *ᵥ averageFast v) s := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hP, averageFast]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum]
  ring

/-- Exact conditional-word lumping for any number of fresh uniform hidden coordinates. -/
theorem averageFast_wordVector [Nonempty F]
    (M : Model (S × F) A) (N : Model S A)
    (hP : ∀ s f t g, M.transition (s,f) (t,g) =
      N.transition s t * uniformWeight F)
    (hE : ∀ s a, N.emission s a = uniformWeight F * ∑ f, M.emission (s,f) a)
    (w : List A) : averageFast (wordVector M w) = wordVector N w := by
  induction w with
  | nil => simpa only [wordVector] using (averageFast_one (S := S) (F := F))
  | cons a w ih =>
    funext s
    change uniformWeight F * (∑ f, M.emission (s,f) a *
      (M.transition *ᵥ wordVector M w) (s,f)) =
      N.emission s a * (N.transition *ᵥ wordVector N w) s
    simp_rw [transition_averageFast M N hP, ih]
    rw [← Finset.sum_mul, ← mul_assoc, ← hE]

/-- `thm:lumping` Averaging over uniform fresh coordinates preserves every word probability. -/
theorem fresh_coordinate_lumping [Nonempty F]
    (M : Model (S × F) A) (N : Model S A)
    (hP : ∀ s f t g, M.transition (s,f) (t,g) =
      N.transition s t * uniformWeight F)
    (hE : ∀ s a, N.emission s a = uniformWeight F * ∑ f, M.emission (s,f) a) :
    SameWordLaw M N := by
  intro w
  have hsum : (∑ s, averageFast (wordVector M w) s) = ∑ s, wordVector N w s := by
    rw [averageFast_wordVector M N hP hE]
  unfold wordProbability
  rw [uniformWeight_prod, Fintype.sum_prod_type]
  calc
    (uniformWeight S * uniformWeight F) * (∑ s, ∑ f, wordVector M w (s,f)) =
        uniformWeight S * (∑ s, averageFast (wordVector M w) s) := by
          simp only [averageFast, ← Finset.mul_sum]
          ring
    _ = uniformWeight S * (∑ s, wordVector N w s) := by rw [hsum]

/-- Complete resampling makes the observed process iid with the average emission law. -/
theorem freshKernel_cons (M : Model S A)
    (hP : ∀ i j, M.transition i j = uniformWeight S) (a : A) (w : List A) :
    wordProbability M (a :: w) =
      (uniformWeight S * ∑ i, M.emission i a) * wordProbability M w := by
  have hv (i : S) : (M.transition *ᵥ wordVector M w) i = wordProbability M w := by
    simp [Matrix.mulVec, dotProduct, hP, wordProbability, ← Finset.mul_sum]
  change uniformWeight S * (∑ i, M.emission i a *
    (M.transition *ᵥ wordVector M w) i) =
    (uniformWeight S * ∑ i, M.emission i a) * wordProbability M w
  simp_rw [hv]
  rw [← Finset.sum_mul]
  ring

/-- An exact description of every iid-resampling observation law. -/
theorem freshKernel_probability [Nonempty S] (M : Model S A)
    (hP : ∀ i j, M.transition i j = uniformWeight S) (w : List A) :
    wordProbability M w =
      (w.map fun a => uniformWeight S * ∑ i, M.emission i a).prod := by
  induction w with
  | nil => simp [wordProbability, wordVector]
  | cons a w ih => rw [freshKernel_cons M hP, ih]; rfl

/-- `thm:binary` The sum of the emission probabilities determines the binary fair-switch law. -/
theorem binary_fair_fibre (a b c d : ℝ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) :
    SameWordLaw (binaryModel (1/2) a b (by norm_num) ha hb)
      (binaryModel (1/2) c d (by norm_num) hc hd) ↔ a + b = c + d := by
  classical
  let M := binaryModel (1/2) a b (by norm_num) ha hb
  let N := binaryModel (1/2) c d (by norm_num) hc hd
  have hPM : ∀ i j, M.transition i j = uniformWeight Bool := by
    intro i j
    cases i <;> cases j <;> norm_num [M, binaryModel, bitKernel, uniformWeight]
  have hPN : ∀ i j, N.transition i j = uniformWeight Bool := by
    intro i j
    cases i <;> cases j <;> norm_num [N, binaryModel, bitKernel, uniformWeight]
  constructor
  · intro h
    have hw := h [true]
    rw [freshKernel_probability M hPM, freshKernel_probability N hPN] at hw
    norm_num [M, N, binaryModel, binaryEmission, uniformWeight] at hw
    linarith
  · intro h w
    rw [freshKernel_probability M hPM, freshKernel_probability N hPN]
    congr 1
    apply List.map_congr_left
    intro y _
    cases y <;>
      simp [M, N, binaryModel, binaryEmission, uniformWeight] <;> linarith

/-- `thm:binary` The binary fibre at fixed sum is an explicit interval. -/
theorem binary_fibre_interval (s a : ℝ) :
    (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ s-a ∧ s-a ≤ 1) ↔
      max 0 (s-1) ≤ a ∧ a ≤ min 1 s := by
  simp only [max_le_iff, le_min_iff]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ <;> constructor <;>
    constructor <;> linarith

/-- `ex:binary` The binary example models have identical word laws. -/
theorem fair_examples_same_word_law : SameWordLaw fairExample₁ fairExample₂ := by
  exact (binary_fair_fibre (1/4) (3/4) (1/3) (2/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)

/-- `ex:binary` Each example has distinct emissions. -/
theorem fair_examples_separated : Separated fairExample₁ ∧ Separated fairExample₂ := by
  constructor
  · intro i j h
    have hh := congrFun h true
    cases i <;> cases j <;> first | rfl |
      norm_num [fairExample₁, binaryModel, binaryEmission] at hh
  · intro i j h
    have hh := congrFun h true
    cases i <;> cases j <;> first | rfl |
      norm_num [fairExample₂, binaryModel, binaryEmission] at hh

/-- `ex:binary` No state permutation matches the example emissions. -/
theorem fair_examples_not_emission_isomorphic :
    ¬ ∃ e : Bool ≃ Bool, ∀ i a, fairExample₁.emission i a = fairExample₂.emission (e i) a := by
  rintro ⟨e, he⟩
  have h := he false true
  cases hj : e false <;>
    norm_num [fairExample₁, fairExample₂, binaryModel, binaryEmission, hj] at h

end IndependentSwitching
