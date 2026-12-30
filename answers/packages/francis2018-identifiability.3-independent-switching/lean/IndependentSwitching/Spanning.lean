module

public import IndependentSwitching.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

noncomputable section
open scoped BigOperators
open Matrix

namespace IndependentSwitching

variable {S T A W : Type*} [Fintype S] [Fintype T] [Fintype A]

omit [Fintype A] in
@[simp] theorem diagonalMap_apply [DecidableEq S]
    (E : S → A → ℝ) (a : A) (v : S → ℝ) (i : S) :
    diagonalMap E a v i = E i a * v i := by
  simp [diagonalMap, Matrix.mulVec_diagonal]

@[simp] theorem observationMap_apply [DecidableEq S]
    (M : Model S A) (a : A) (v : S → ℝ) (i : S) :
    observationMap M a v i = M.emission i a * (M.transition *ᵥ v) i := by
  simp [observationMap]

@[simp] theorem observationMap_word [DecidableEq S]
    (M : Model S A) (a : A) (w : List A) :
    observationMap M a (wordVector M w) = wordVector M (a :: w) := by
  funext i
  simp [wordVector]

omit [Fintype S] in
theorem exists_distinguishing_coordinate (E : S → A → ℝ)
    (hE : Function.Injective E) {i j : S} (hij : i ≠ j) :
    ∃ a, E i a ≠ E j a := by
  classical
  by_contra h
  apply hij
  apply hE
  funext a
  exact not_not.mp ((not_exists.mp h) a)

/-- A subspace containing constants and invariant under a separating family of diagonal
operators is the full coordinate space. The proof constructs every coordinate indicator. -/
theorem diagonal_invariant_top [DecidableEq S] (E : S → A → ℝ)
    (hE : Function.Injective E) (V : Submodule ℝ (S → ℝ))
    (h1 : (1 : S → ℝ) ∈ V)
    (hD : ∀ a v, v ∈ V → diagonalMap E a v ∈ V) : V = ⊤ := by
  classical
  have isolate (i : S) (t : Finset S) (hi : i ∉ t) :
      ∃ v : S → ℝ, v ∈ V ∧ v i = 1 ∧ ∀ j ∈ t, v j = 0 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, h1, rfl, by simp⟩
    | @insert j t hj ih =>
      have hit : i ∉ t := fun h => hi (Finset.mem_insert_of_mem h)
      have hij : i ≠ j := by
        intro h
        subst j
        exact hi (Finset.mem_insert_self _ _)
      obtain ⟨v, hv, hvi, hvt⟩ := ih hit
      obtain ⟨a, ha⟩ := exists_distinguishing_coordinate E hE hij
      have hd : E i a - E j a ≠ 0 := sub_ne_zero.mpr ha
      let v' : S → ℝ := (E i a - E j a)⁻¹ •
        (diagonalMap E a v - E j a • v)
      refine ⟨v', V.smul_mem _ (V.sub_mem (hD a v hv) (V.smul_mem _ hv)), ?_, ?_⟩
      · simp [v', hvi, hd]
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · simp [v']
        · simp [v', hvt k hk]
  have hsingle (i : S) : Pi.single i (1 : ℝ) ∈ V := by
    obtain ⟨v, hv, hvi, hvt⟩ := isolate i (Finset.univ.erase i) (by simp)
    have hv' : v = Pi.single i 1 := by
      funext j
      by_cases h : j = i
      · subst j
        simpa using hvi
      · simp [h, hvt j (by simp [h])]
    simpa [hv'] using hv
  apply top_unique
  intro v _
  have hv : v = ∑ i : S, v i • Pi.single i (1 : ℝ) := by
    funext j
    simp [Pi.single_apply]
  rw [hv]
  exact V.sum_mem fun i _ => V.smul_mem _ (hsingle i)

/-- The transition is the sum of observation operators because emission rows sum to one. -/
theorem transition_eq_sum_observations [DecidableEq S]
    (M : Model S A) (v : S → ℝ) :
    M.transition *ᵥ v = ∑ a : A, observationMap M a v := by
  funext i
  simp only [Finset.sum_apply, observationMap_apply]
  rw [← Finset.sum_mul, M.emission_sum, one_mul]

/-- Every conditional future vector is reachable from the empty-word vector. -/
theorem word_span_top [DecidableEq S] (M : Model S A)
    (hP : Nonsingular M) (hE : Separated M) :
    Submodule.span ℝ (Set.range (wordVector M)) = ⊤ := by
  let V := Submodule.span ℝ (Set.range (wordVector M))
  have hw (w : List A) : wordVector M w ∈ V := Submodule.subset_span ⟨w, rfl⟩
  have ho (a : A) (v : S → ℝ) (hv : v ∈ V) : observationMap M a v ∈ V := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro x ⟨w, rfl⟩
      rw [observationMap_word]
      exact hw (a :: w)
    · simp
    · intro x y _ _ hx hy
      simpa only [map_add] using V.add_mem hx hy
    · intro c x _ hx
      simpa only [map_smul] using V.smul_mem c hx
  have hp (v : S → ℝ) (hv : v ∈ V) : M.transition.mulVecLin v ∈ V := by
    change M.transition *ᵥ v ∈ V
    rw [transition_eq_sum_observations]
    exact V.sum_mem fun a _ => ho a v hv
  have hs : Set.SurjOn M.transition.mulVecLin V V :=
    (LinearMap.injOn_iff_surjOn hp).mp (fun x _ y _ h => hP h)
  apply diagonal_invariant_top M.emission hE V
  · exact hw []
  · intro a v hv
    obtain ⟨u, hu, huv⟩ := hs hv
    rw [← huv]
    exact ho a u hu

/-- `lem:span` The word features span the hidden coordinate space. -/
theorem feature_span_top [DecidableEq S] (M : Model S A)
    (hP : Nonsingular M) (hE : Separated M) :
    Submodule.span ℝ (Set.range (feature M)) = ⊤ := by
  have himage : M.transition.mulVecLin '' Set.range (wordVector M) =
      Set.range (feature M) := by
    ext x
    constructor
    · rintro ⟨y, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨wordVector M w, ⟨w, rfl⟩, rfl⟩
  rw [← himage, ← Submodule.map_span, word_span_top M hP hE, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hP)

/-- A vector orthogonal to a spanning family vanishes. -/
theorem zero_of_dot_features (f : W → S → ℝ)
    (hf : Submodule.span ℝ (Set.range f) = ⊤) (v : S → ℝ)
    (h : ∀ w, v ⬝ᵥ f w = 0) : v = 0 := by
  apply dotProduct_eq_zero
  intro x
  have hx : x ∈ Submodule.span ℝ (Set.range f) := by rw [hf]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨w, rfl⟩
    exact h w
  · simp
  · intro y z _ _ hy hz
    simp [dotProduct_add, hy, hz]
  · intro c y _ hy
    simp [dotProduct_smul, hy]

end IndependentSwitching
