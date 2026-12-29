module
public import MultistateLikelihood.Forest
public import MultistateLikelihood.Mixture
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Finset SimpleGraph
namespace MultistateLikelihood
universe u
attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Probability of the character under independent edge cuts and uniform component states. -/
def likelihood {r : ℕ} (G : SimpleGraph V) (L : Finset V) (χ : V → Fin r)
    (q : G.edgeSet → ℝ) : ℝ := by
  classical
  exact mixture q (fun D => forestProbability (cutGraph G D) L χ)

def maximumLikelihood {r : ℕ} (G : SimpleGraph V) (L : Finset V) (χ : V → Fin r) : ℝ :=
  ((r : ℝ)⁻¹) ^ minimumBlocks G L χ

theorem forestProbability_le_maximum {r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph V)
    (L : Finset V) (χ : V → Fin r) (D : Finset G.edgeSet) :
    forestProbability (cutGraph G D) L χ ≤ maximumLikelihood G L χ := by
  classical
  rw [forestProbability_eq]
  unfold maximumLikelihood
  split_ifs with h
  · apply pow_le_pow_of_le_one (by positivity)
    · apply inv_le_one_of_one_le₀
      exact_mod_cast (by omega : 1 ≤ r)
    · exact minimumBlocks_le G L χ D h
  · positivity

theorem forestProbability_eq_maximum_iff {r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph V)
    (L : Finset V) (χ : V → Fin r) (D : Finset G.edgeSet) :
    forestProbability (cutGraph G D) L χ = maximumLikelihood G L χ ↔
      Compatible (cutGraph G D) L χ ∧
        occupiedCount (cutGraph G D) L = minimumBlocks G L χ := by
  classical
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hp : 0 < (r : ℝ)⁻¹ := inv_pos.mpr hr0
  have hp1 : (r : ℝ)⁻¹ ≠ 1 := ne_of_lt (inv_lt_one_of_one_lt₀ hr1)
  rw [forestProbability_eq]
  unfold maximumLikelihood
  by_cases h : Compatible (cutGraph G D) L χ
  · simp only [h, if_true, true_and]
    exact (pow_right_injective₀ hp hp1).eq_iff
  · simp only [h, if_false, false_and, iff_false]
    exact ne_of_lt (pow_pos hp _)

theorem optimal_cuts_interval {r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph V)
    (L : Finset V) (χ : V → Fin r) (A B C : Finset G.edgeSet)
    (hAB : A ⊆ B) (hBC : B ⊆ C)
    (hA : forestProbability (cutGraph G A) L χ = maximumLikelihood G L χ)
    (hC : forestProbability (cutGraph G C) L χ = maximumLikelihood G L χ) :
    forestProbability (cutGraph G B) L χ = maximumLikelihood G L χ := by
  rw [forestProbability_eq_maximum_iff hr] at hA hC ⊢
  refine ⟨compatible_of_le (cutGraph_antitone G hAB) hA.1, ?_⟩
  have h1 := occupiedCount_antitone (cutGraph_antitone G hAB) L
  have h2 := occupiedCount_antitone (cutGraph_antitone G hBC) L
  omega

theorem likelihood_le_maximum {r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph V)
    (L : Finset V) (χ : V → Fin r) (q : G.edgeSet → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) :
    likelihood G L χ q ≤ maximumLikelihood G L χ := by
  classical
  exact mixture_le q hq _ _ (forestProbability_le_maximum hr G L χ)

/-- Complete two-forest characterization, including all boundary and continuum maximizers. -/
theorem likelihood_eq_maximum_iff {r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph V)
    (L : Finset V) (χ : V → Fin r) (q : G.edgeSet → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) :
    likelihood G L χ q = maximumLikelihood G L χ ↔
      Compatible (cutGraph G (forced q)) L χ ∧
      occupiedCount (cutGraph G (forced q)) L = minimumBlocks G L χ ∧
      occupiedCount (cutGraph G (possible q)) L = minimumBlocks G L χ := by
  classical
  rw [likelihood, mixture_eq_iff_extremes q hq _ _
    (forestProbability_le_maximum hr G L χ) (optimal_cuts_interval hr G L χ)]
  simp only [forestProbability_eq_maximum_iff hr]
  constructor
  · rintro ⟨⟨hA, hAc⟩, ⟨_, hCc⟩⟩
    exact ⟨hA, hAc, hCc⟩
  · rintro ⟨hA, hAc, hCc⟩
    exact ⟨⟨hA, hAc⟩,
      ⟨compatible_of_le (cutGraph_antitone G (forced_subset_possible q)) hA, hCc⟩⟩

/-- The formal maximum is attained at a corner of the parameter cube. -/
theorem maximumLikelihood_attained {r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph V)
    (L : Finset V) (χ : V → Fin r) :
    ∃ q : G.edgeSet → ℝ, (∀ e, 0 ≤ q e ∧ q e ≤ 1) ∧
      likelihood G L χ q = maximumLikelihood G L χ := by
  classical
  obtain ⟨D, hD, hcount⟩ := minimumBlocks_attained G L χ
  let q : G.edgeSet → ℝ := fun e => if e ∈ D then 1 else 0
  have hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1 := by intro e; dsimp [q]; split_ifs <;> norm_num
  refine ⟨q, hq, ?_⟩
  rw [likelihood_eq_maximum_iff hr G L χ q hq]
  have hf : forced q = D := by ext e; simp [q]
  have hp : possible q = D := by
    ext e
    by_cases he : e ∈ D <;> simp [q, he]
  simpa [hf, hp] using And.intro hD (And.intro hcount hcount)

/-- The criterion is genuinely global optimization over the whole parameter cube. -/
theorem global_maximizer_iff {r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph V)
    (L : Finset V) (χ : V → Fin r) (q : G.edgeSet → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) :
    (∀ q' : G.edgeSet → ℝ, (∀ e, 0 ≤ q' e ∧ q' e ≤ 1) →
      likelihood G L χ q' ≤ likelihood G L χ q) ↔
      Compatible (cutGraph G (forced q)) L χ ∧
      occupiedCount (cutGraph G (forced q)) L = minimumBlocks G L χ ∧
      occupiedCount (cutGraph G (possible q)) L = minimumBlocks G L χ := by
  rw [← likelihood_eq_maximum_iff hr G L χ q hq]
  constructor
  · intro h
    obtain ⟨q', hq', hm⟩ := maximumLikelihood_attained hr G L χ
    exact le_antisymm (likelihood_le_maximum hr G L χ q hq) (hm ▸ h q' hq')
  · intro h q' hq'
    rw [h]
    exact likelihood_le_maximum hr G L χ q' hq'

end MultistateLikelihood
