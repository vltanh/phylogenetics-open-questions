module

public import BinaryNCM.Defs

/-! Continuous-box optimization is reduced to vertices by coordinate affinity.
This proves the continuous bound rather than assuming an endpoint likelihood table.
Source-reviewed draft, not compiled. -/

@[expose] public section
namespace BinaryNCM

open scoped BigOperators

/-- Affinity in each coordinate, normalized at zero and one. -/
def CoordinateAffine {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ p i x, f (Function.update p i x) =
    x * f (Function.update p i 1) + (1 - x) * f (Function.update p i 0)

theorem affine_box_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (u M : ℝ) (hu : 0 ≤ u)
    (hf : CoordinateAffine f)
    (hv : ∀ p, (∀ i, p i = 0 ∨ p i = u) → f p ≤ M)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ u) : f p ≤ M := by
  classical
  have aux : ∀ (S : Finset ι) (q : ι → ℝ),
      (∀ i, 0 ≤ q i ∧ q i ≤ u) →
      (∀ i, i ∉ S → q i = 0 ∨ q i = u) → f q ≤ M := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro q _ hq
        exact hv q (fun i => hq i (by simp))
    | @insert i S hi ih =>
        intro q hq hcorner
        let q0 := Function.update q i 0
        let qu := Function.update q i u
        have hq0 : ∀ j, 0 ≤ q0 j ∧ q0 j ≤ u := by
          intro j
          by_cases hj : j = i
          · subst j
            simp [q0, hu]
          · simpa [q0, hj] using hq j
        have hqu : ∀ j, 0 ≤ qu j ∧ qu j ≤ u := by
          intro j
          by_cases hj : j = i
          · subst j
            simp [qu, hu]
          · simpa [qu, hj] using hq j
        have hc0 : ∀ j, j ∉ S → q0 j = 0 ∨ q0 j = u := by
          intro j hj
          by_cases hji : j = i
          · subst j
            simp [q0]
          · simpa [q0, hji] using hcorner j (by simp [hji, hj])
        have hcu : ∀ j, j ∉ S → qu j = 0 ∨ qu j = u := by
          intro j hj
          by_cases hji : j = i
          · subst j
            simp [qu]
          · simpa [qu, hji] using hcorner j (by simp [hji, hj])
        have hz : f q0 ≤ M := ih q0 hq0 hc0
        have he : f qu ≤ M := ih qu hqu hcu
        have hx := hf q i (q i)
        have hend := hf q i u
        have self : Function.update q i (q i) = q := by
          funext j
          by_cases hj : j = i <;> simp [hj]
        rw [self] at hx
        change f qu = u * f (Function.update q i 1) +
          (1 - u) * f q0 at hend
        change f q = q i * f (Function.update q i 1) +
          (1 - q i) * f q0 at hx
        by_cases hsl : f (Function.update q i 1) ≤ f q0
        · have hn := mul_nonneg (hq i).1 (sub_nonneg.mpr hsl)
          nlinarith
        · have hn := mul_nonneg (sub_nonneg.mpr (hq i).2)
              (sub_nonneg.mpr (le_of_not_ge hsl))
          nlinarith
  exact aux Finset.univ p hp (by simp)

theorem transition_affine (x : ℝ) (a b : Bool) :
    transition x a b = x * transition 1 a b + (1 - x) * transition 0 a b := by
  by_cases h : a = b <;> simp [transition, h]

theorem term_affine (t : Topology) (f : Character) (p : Params)
    (s : Hidden) (i : Fin 7) (x : ℝ) :
    term t f (Function.update p i x) s =
      x * term t f (Function.update p i 1) s +
      (1 - x) * term t f (Function.update p i 0) s := by
  fin_cases i
  · simp only [term, leftRate, rightRate]
    simp [Function.update]
    rw [transition_affine x (bit s 0) (f (tips t 0))]
    ring
  · simp only [term, leftRate, rightRate]
    simp [Function.update]
    rw [transition_affine x (bit s 0) (f (tips t 1))]
    ring
  · simp only [term, leftRate, rightRate]
    simp [Function.update]
    rw [transition_affine x (bit s 1) (f (tips t 2))]
    ring
  · simp only [term, leftRate, rightRate]
    simp [Function.update]
    rw [transition_affine x (bit s 1) (f (tips t 3))]
    ring
  · simp only [term, leftRate, rightRate]
    simp [Function.update]
    rw [transition_affine x (bit s 2) (f (tips t 4))]
    ring
  · cases h : leftActive t
    · simp [term, leftRate, rightRate, h, Function.update] <;> ring
    · simp [term, leftRate, rightRate, h, Function.update]
      rw [transition_affine x (bit s 0) (bit s 2)]
      ring
  · cases h : rightActive t
    · simp [term, leftRate, rightRate, h, Function.update] <;> ring
    · simp [term, leftRate, rightRate, h, Function.update]
      rw [transition_affine x (bit s 1) (bit s 2)]
      ring

theorem probability_affine (t : Topology) (f : Character) :
    CoordinateAffine (probability t f) := by
  intro p i x
  calc
    probability t f (Function.update p i x) = (1 / 2) *
        ∑ s : Hidden, (x * term t f (Function.update p i 1) s +
          (1 - x) * term t f (Function.update p i 0) s) := by
      apply congrArg (fun z : ℝ => (1 / 2) * z)
      apply Finset.sum_congr rfl
      intro s _
      exact term_affine t f p s i x
    _ = x * probability t f (Function.update p i 1) +
        (1 - x) * probability t f (Function.update p i 0) := by
      rw [Finset.sum_add_distrib]
      simp only [probability, ← Finset.mul_sum]
      ring

theorem corners_exhaustive (u : ℝ) (p : Params)
    (h : ∀ i, p i = 0 ∨ p i = u) : ∃ v : Vertex, p = corner u v := by
  rcases h 0 with h0 | h0
  · rcases h 1 with h1 | h1
    · rcases h 2 with h2 | h2
      · rcases h 3 with h3 | h3
        · rcases h 4 with h4 | h4
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨0, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨64, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨32, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨96, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨16, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨80, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨48, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨112, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
        · rcases h 4 with h4 | h4
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨8, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨72, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨40, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨104, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨24, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨88, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨56, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨120, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
      · rcases h 3 with h3 | h3
        · rcases h 4 with h4 | h4
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨4, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨68, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨36, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨100, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨20, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨84, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨52, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨116, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
        · rcases h 4 with h4 | h4
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨12, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨76, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨44, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨108, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨28, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨92, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨60, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨124, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
    · rcases h 2 with h2 | h2
      · rcases h 3 with h3 | h3
        · rcases h 4 with h4 | h4
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨2, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨66, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨34, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨98, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨18, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨82, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨50, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨114, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
        · rcases h 4 with h4 | h4
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨10, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨74, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨42, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨106, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨26, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨90, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨58, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨122, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
      · rcases h 3 with h3 | h3
        · rcases h 4 with h4 | h4
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨6, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨70, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨38, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨102, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨22, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨86, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨54, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨118, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
        · rcases h 4 with h4 | h4
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨14, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨78, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨46, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨110, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨30, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨94, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨62, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨126, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
  · rcases h 1 with h1 | h1
    · rcases h 2 with h2 | h2
      · rcases h 3 with h3 | h3
        · rcases h 4 with h4 | h4
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨1, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨65, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨33, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨97, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨17, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨81, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨49, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨113, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
        · rcases h 4 with h4 | h4
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨9, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨73, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨41, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨105, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨25, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨89, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨57, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨121, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
      · rcases h 3 with h3 | h3
        · rcases h 4 with h4 | h4
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨5, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨69, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨37, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨101, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨21, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨85, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨53, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨117, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
        · rcases h 4 with h4 | h4
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨13, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨77, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨45, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨109, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨29, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨93, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨61, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨125, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
    · rcases h 2 with h2 | h2
      · rcases h 3 with h3 | h3
        · rcases h 4 with h4 | h4
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨3, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨67, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨35, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨99, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨19, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨83, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨51, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨115, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
        · rcases h 4 with h4 | h4
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨11, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨75, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨43, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨107, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨27, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨91, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨59, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨123, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
      · rcases h 3 with h3 | h3
        · rcases h 4 with h4 | h4
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨7, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨71, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨39, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨103, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨23, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨87, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨55, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨119, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
        · rcases h 4 with h4 | h4
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨15, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨79, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨47, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨111, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
          · rcases h 5 with h5 | h5
            · rcases h 6 with h6 | h6
              · refine ⟨31, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨95, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
            · rcases h 6 with h6 | h6
              · refine ⟨63, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]
              · refine ⟨127, ?_⟩
                funext j
                fin_cases j <;> norm_num [corner, h0, h1, h2, h3, h4, h5, h6]

theorem corner_inBox {u : ℝ} (hu : 0 ≤ u) (v : Vertex) : InBox u (corner u v) := by
  intro i
  simp only [corner]
  split_ifs <;> simp [hu]

/-- Lemma 4: the finite vertex maximum is exactly the continuous-box maximum. -/
theorem continuous_maximum {u : ℝ} (hu : 0 ≤ u) (t : Topology) (f : Character) :
    (∀ p, InBox u p → probability t f p ≤ siteML u t f) ∧
      ∃ p, InBox u p ∧ probability t f p = siteML u t f := by
  constructor
  · intro p hp
    apply affine_box_bound (probability t f) u (siteML u t f) hu (probability_affine t f)
    · intro q hq
      obtain ⟨v, rfl⟩ := corners_exhaustive u q hq
      exact Finset.le_sup' _ (Finset.mem_univ v)
    · exact hp
  · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup'
      (s := (Finset.univ : Finset Vertex)) Finset.univ_nonempty
      (fun v => probability t f (corner u v))
    exact ⟨corner u v, corner_inBox hu v, hv.symm⟩

theorem transition_nonnegative {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (x y : Bool) : 0 ≤ transition p x y := by
  unfold transition
  split_ifs <;> linarith

theorem probability_nonnegative {u : ℝ} (hu : 0 ≤ u) (h1 : u ≤ 1)
    (t : Topology) (f : Character) (p : Params) (hp : InBox u p) :
    0 ≤ probability t f p := by
  have hl : 0 ≤ leftRate t p ∧ leftRate t p ≤ u := by
    cases h : leftActive t <;> simp [leftRate, h, hu, hp 5]
  have hr : 0 ≤ rightRate t p ∧ rightRate t p ≤ u := by
    cases h : rightActive t <;> simp [rightRate, h, hu, hp 6]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro s _
  have h0 := transition_nonnegative (hp 0).1 ((hp 0).2.trans h1)
    (bit s 0) (f (tips t 0))
  have h1' := transition_nonnegative (hp 1).1 ((hp 1).2.trans h1)
    (bit s 0) (f (tips t 1))
  have h2 := transition_nonnegative (hp 2).1 ((hp 2).2.trans h1)
    (bit s 1) (f (tips t 2))
  have h3 := transition_nonnegative (hp 3).1 ((hp 3).2.trans h1)
    (bit s 1) (f (tips t 3))
  have h4 := transition_nonnegative (hp 4).1 ((hp 4).2.trans h1)
    (bit s 2) (f (tips t 4))
  have h5 := transition_nonnegative hl.1 (hl.2.trans h1) (bit s 0) (bit s 2)
  have h6 := transition_nonnegative hr.1 (hr.2.trans h1) (bit s 1) (bit s 2)
  dsimp only [term]
  positivity

theorem siteML_nonnegative {u : ℝ} (hu : 0 ≤ u) (h1 : u ≤ 1)
    (t : Topology) (f : Character) : 0 ≤ siteML u t f := by
  exact (probability_nonnegative hu h1 t f (corner u 0) (corner_inBox hu 0)).trans
    (Finset.le_sup' _ (Finset.mem_univ (0 : Vertex)))

/-- Independent edge vectors at every site attain the product of the individual maxima. -/
theorem independent_sites_maximum {ι : Type*} [Fintype ι]
    {u : ℝ} (hu : 0 ≤ u) (h1 : u ≤ 1) (t : Topology) (f : ι → Character) :
    (∀ p : ι → Params, (∀ i, InBox u (p i)) →
      (∏ i, probability t (f i) (p i)) ≤ ∏ i, siteML u t (f i)) ∧
    ∃ p : ι → Params, (∀ i, InBox u (p i)) ∧
      (∏ i, probability t (f i) (p i)) = ∏ i, siteML u t (f i) := by
  classical
  constructor
  · intro p hp
    exact Finset.prod_le_prod₀
      (fun i _ => probability_nonnegative hu h1 t (f i) (p i) (hp i))
      (fun i _ => (continuous_maximum hu t (f i)).1 (p i) (hp i))
  · choose p hp heq using fun i => (continuous_maximum hu t (f i)).2
    exact ⟨p, hp, Finset.prod_congr rfl (fun i _ => heq i)⟩

end BinaryNCM
