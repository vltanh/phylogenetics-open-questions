module

public import LikelihoodFaces.Main

@[expose] public section

universe uV uE uX uS

namespace LikelihoodFaces

variable {V : Type uV} {E : Type uE} {X : Type uX}
  [Fintype E] [DecidableEq E] [Fintype X]

/-- Closed coordinate face: fixed-one edges D, fixed-zero edges outside A. -/
def InFace (D A : Finset E) (q : E → ℝ) : Prop :=
  InCube q ∧ (∀ e ∈ D, q e = 1) ∧ (∀ e, e ∉ A → q e = 0)

lemma in_own_face {q : E → ℝ} (hq : InCube q) : InFace (forced q) (possible q) q := by
  refine ⟨hq, ?_, ?_⟩
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · intro e he
    apply le_antisymm _ (hq e).1
    by_contra hn
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, lt_of_not_ge hn⟩)

/-- Every point of a good coordinate face is a global maximizer. -/
theorem face_all_maximizers {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X)
    (χ : X → Fin r) (D A : Finset E) (hD : Compatible G χ D)
    (hA : blocks G A = minBlocks G χ) {q : E → ℝ} (hq : InFace D A q) :
    likelihood G χ q = optimum G χ := by
  have hDF : D ⊆ forced q := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hq.2.1 e he⟩
  have hPA : possible q ⊆ A := by
    intro e he
    by_contra hn
    have heq := hq.2.2 e hn
    have hp := (Finset.mem_filter.mp he).2
    simp [heq] at hp
  have hF : Compatible G χ (forced q) := compatible_mono G χ hDF hD
  have hP : Compatible G χ (possible q) := compatible_mono G χ forced_subset_possible hF
  apply (maximizer_iff hr G χ hq.1).mpr
  refine ⟨hF, Nat.le_antisymm ?_ (minBlocks_le G χ hP)⟩
  exact hA ▸ blocks_mono G hPA

/-- All maximizing parameters form exactly the union of the good closed coordinate faces. -/
theorem maximizer_faces_iff {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X)
    (χ : X → Fin r) {q : E → ℝ} (hq : InCube q) :
    likelihood G χ q = optimum G χ ↔
      ∃ D A : Finset E, D ⊆ A ∧ Compatible G χ D ∧
        blocks G A = minBlocks G χ ∧ InFace D A q := by
  constructor
  · intro h
    obtain ⟨hD, hA⟩ := (maximizer_iff hr G χ hq).mp h
    exact ⟨forced q, possible q, forced_subset_possible, hD, hA, in_own_face hq⟩
  · rintro ⟨D, A, _, hD, hA, hface⟩
    exact face_all_maximizers hr G χ D A hD hA hface

/-- The exact numerical values of strictly interior edge probabilities do not affect optimality. -/
theorem same_boundary_pattern {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X)
    (χ : X → Fin r) {q p : E → ℝ} (hq : InCube q) (hp : InCube p)
    (hf : forced q = forced p) (ha : possible q = possible p) :
    likelihood G χ q = optimum G χ ↔ likelihood G χ p = optimum G χ := by
  rw [maximizer_iff hr G χ hq, maximizer_iff hr G χ hp, hf, ha]

/-- Algebraic normalization of the symmetric edge transition, with q = r p. -/
theorem symmetric_transition {r : ℕ} (hr : 2 ≤ r) (p : ℝ) (a b : Fin r) :
    (1 - (r : ℝ) * p) * (if a = b then 1 else 0) + ((r : ℝ) * p) / r =
      if a = b then 1 - ((r : ℝ) - 1) * p else p := by
  have hr0 : (r : ℝ) ≠ 0 := ne_of_gt (lt_trans zero_lt_one
    (by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hr)))
  by_cases hab : a = b
  · simp [hab, mul_div_cancel_left₀ p hr0] <;> ring
  · simp [hab, mul_div_cancel_left₀ p hr0]

end LikelihoodFaces
