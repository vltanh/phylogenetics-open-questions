import BookPCA.Global

noncomputable section
open scoped BigOperators
namespace BookPCA

-- BEGIN GEOMETRY DEFINITIONS
/-- Spine representatives with different page labels are identified by zero distance. -/
structure BookPoint (K : Type*) where
  page : K
  x : ℝ
  y : ℝ

def BookPoint.Valid {K : Type*} (p : BookPoint K) : Prop := 0 ≤ p.y

def bookSquared {K : Type*} [DecidableEq K] (p q : BookPoint K) : ℝ :=
  (p.x - q.x) ^ 2 + (if p.page = q.page then (p.y - q.y) ^ 2 else (p.y + q.y) ^ 2)

def planePoint {K : Type*} (j k : K) (X Z : ℝ) : BookPoint K :=
  ⟨if 0 ≤ Z then j else k, X, |Z|⟩

def observation {I K : Type*} (D : Sample I K) (i : I) : BookPoint K := ⟨D.page i, D.x i, D.y i⟩
-- END GEOMETRY DEFINITIONS

variable {I K : Type*} [DecidableEq K]

/-- The computational loss is exactly the intrinsic squared book metric. -/
theorem actual_book_cost (D : Sample I K) (j k : K) (hjk : j ≠ k) (X Z : ℝ) (i : I) :
    bookSquared (planePoint j k X Z) (observation D i) = pairCost D j k X Z i := by
  by_cases hz : 0 ≤ Z
  · by_cases hj : D.page i = j
    · simp [bookSquared, planePoint, observation, pairCost, hz, hj, abs_of_nonneg hz]
    · by_cases hk : D.page i = k
      · simp [bookSquared, planePoint, observation, pairCost, hz, hj, hk, hjk, Ne.symm hjk, abs_of_nonneg hz]
      · simp [bookSquared, planePoint, observation, pairCost, hz, hj, hk, Ne.symm hj, abs_of_nonneg hz]
  · have hz' : Z ≤ 0 := le_of_lt (lt_of_not_ge hz)
    by_cases hj : D.page i = j
    · simp only [bookSquared, planePoint, observation, pairCost, hz, hj, hjk, Ne.symm hjk,
        abs_of_nonpos hz', ↓reduceIte]
      ring
    · by_cases hk : D.page i = k
      · simp only [bookSquared, planePoint, observation, pairCost, hz, hj, hk, Ne.symm hjk,
          abs_of_nonpos hz', ↓reduceIte]
        ring
      · simp [bookSquared, planePoint, observation, pairCost, hz, hj, hk, Ne.symm hk, abs_of_nonpos hz']

/-- Every pair plane is isometric to the Euclidean plane. -/
theorem pair_plane_isometry (j k : K) (hjk : j ≠ k) (X Z X' Z' : ℝ) :
    bookSquared (planePoint j k X Z) (planePoint j k X' Z') = (X - X') ^ 2 + (Z - Z') ^ 2 := by
  by_cases hz : 0 ≤ Z <;> by_cases hz' : 0 ≤ Z'
  · simp [bookSquared, planePoint, hz, hz', abs_of_nonneg hz, abs_of_nonneg hz']
  · have hn : Z' ≤ 0 := le_of_lt (lt_of_not_ge hz')
    simp [bookSquared, planePoint, hz, hz', abs_of_nonneg hz, abs_of_nonpos hn, hjk] <;> ring
  · have hn : Z ≤ 0 := le_of_lt (lt_of_not_ge hz)
    simp only [bookSquared, planePoint, hz, hz', abs_of_nonpos hn, abs_of_nonneg hz',
      Ne.symm hjk, ↓reduceIte]
    ring
  · have hn : Z ≤ 0 := le_of_lt (lt_of_not_ge hz)
    have hn' : Z' ≤ 0 := le_of_lt (lt_of_not_ge hz')
    simp only [bookSquared, planePoint, hz, hz', abs_of_nonpos hn, abs_of_nonpos hn', ↓reduceIte]
    ring

/-- Straight pair-plane paths have the required constant-speed squared distance. -/
theorem affine_path_metric (j k : K) (hjk : j ≠ k) (x z u v t t' : ℝ) :
    bookSquared (planePoint j k (x + t * u) (z + t * v))
      (planePoint j k (x + t' * u) (z + t' * v)) = (t - t') ^ 2 * (u ^ 2 + v ^ 2) := by
  rw [pair_plane_isometry j k hjk]
  ring

/-- Every pair of valid book points occurs in a common pair plane (up to the
zero-distance equivalence of spine representatives). -/
theorem endpoints_in_plane (j₀ k₀ : K) (h₀ : j₀ ≠ k₀)
    (p q : BookPoint K) (hp : p.Valid) (hq : q.Valid) :
    ∃ j k, j ≠ k ∧ ∃ z z',
      bookSquared (planePoint j k p.x z) p = 0 ∧ bookSquared (planePoint j k q.x z') q = 0 := by
  classical
  change 0 ≤ p.y at hp
  change 0 ≤ q.y at hq
  by_cases he : p.page = q.page
  · let k := if p.page = j₀ then k₀ else j₀
    have hpk : p.page ≠ k := by
      dsimp [k]
      split_ifs with h
      · simpa [h] using h₀
      · exact h
    refine ⟨p.page, k, hpk, p.y, q.y, ?_, ?_⟩
    · simp [bookSquared, planePoint, hp, abs_of_nonneg hp]
    · simp [bookSquared, planePoint, hq, abs_of_nonneg hq, he]
  · refine ⟨p.page, q.page, he, p.y, -q.y, ?_, ?_⟩
    · simp [bookSquared, planePoint, hp, abs_of_nonneg hp]
    · by_cases hz : q.y = 0
      · simp [bookSquared, planePoint, hz]
      · have hneg : ¬0 ≤ -q.y := not_le.mpr (neg_neg_of_pos (lt_of_le_of_ne hq (Ne.symm hz)))
        simp [bookSquared, planePoint, hneg, abs_neg, abs_of_nonneg hq]

variable [Fintype I]

/-- The finite algorithm's optimum admits explicit finite endpoints and is
optimal even when compared with arbitrary unit-frame fits on other page pairs.
Taking projections inside the recovered interval leaves its value unchanged. -/
theorem finite_optimal_segment [Fintype K] (D : Sample I K) (hD : Nonnegative D)
    (hW : 0 < totalWeight D) (j₀ k₀ : K) (h₀ : j₀ ≠ k₀) :
    ∃ m ∈ candidateModels D, m.Valid ∧ ∃ j k, j ≠ k ∧ ∃ q : Frame I, UnitFrame q ∧
      ∃ lo hi : ℝ, lo ≤ hi ∧ (∀ i, q.2.2 i ∈ Set.Icc lo hi) ∧
      frameLoss D j k q = m.loss D ∧
      ∀ j' k' (q' : Frame I), j' ≠ k' → UnitFrame q' → frameLoss D j k q ≤ frameLoss D j' k' q' := by
  obtain ⟨m, hm, hmv, hmin⟩ := finite_global_optimum D hD hW j₀ k₀ h₀
  obtain ⟨j, k, hjk, q, hq, he⟩ := model_to_frame D hD j₀ k₀ h₀ m hmv
  obtain ⟨lo, hi, hle, hint⟩ := finite_parameter_interval q.2.2
  refine ⟨m, hm, hmv, j, k, hjk, q, hq, lo, hi, hle, hint, he, ?_⟩
  intro j' k' q' hne' hq'
  obtain ⟨m', hm', hdown⟩ := frame_to_model D hD j' k' hne' q' hq'
  rw [he]
  exact (hmin m' hm').trans hdown

end BookPCA
end
