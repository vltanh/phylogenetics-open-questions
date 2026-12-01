module
public import SokalDrop.Law
import Mathlib.Tactic

public noncomputable section
namespace SokalDrop
open Set MeasureTheory ProbabilityTheory
open scoped InnerProductSpace BigOperators
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq J]

theorem path_event (p : Prefix J) (target : J) (known : J → E) (axis azimuth : E)
    (hseed : p.seed.1 ≠ p.seed.2) (hpairs : ∀ q ∈ p.pairPool, q.1 ≠ q.2)
    (helig : eligible (nucleus p) p.remaining (p.previousEntrants ++ [target])) :
    pathWins p target known axis azimuth = region (pathRules p target known axis azimuth) := by
  ext u
  have hs := seed_iff target known axis azimuth p.pairStrict p.seed p.pairPool hseed hpairs u
  have ha := admissions_iff target known axis azimuth p.taxonStrict (nucleus p) p.remaining
    (p.previousEntrants ++ [target]) helig u
  dsimp only at hs
  dsimp only [pathWins, mem_ofPred_eq]
  rw [← hs, ← ha]
  simp only [pathRules, region, mem_ofPred_eq, List.mem_append, or_imp, forall_and]

theorem entrant_drop (p : Prefix J) (target : J) (known : J → E) (axis azimuth : E)
    (hnew : target ∉ lastGroup p) {ρ : ℝ} (hresult : resultant (lastGroup p) known = ρ • axis)
    (haxis : ⟪axis,axis⟫_ℝ = 1) (haz : ⟪azimuth,axis⟫_ℝ = 0) (u : ℝ) :
    entryDrop p target known axis azimuth u = previousLevel p known - ρ * coord u := by
  unfold entryDrop avgScore
  congr 1
  have he : (∑ i ∈ lastGroup p, ⟪direction target known axis azimuth u target,
      direction target known axis azimuth u i⟫_ℝ) =
      ∑ i ∈ lastGroup p, ⟪point axis azimuth u, known i⟫_ℝ := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [direction, show i ≠ target from fun h => hnew (h ▸ hi)]
  rw [he, score_resultant, hresult, axial_score haxis haz]

/-- The level drop of the entering winner, conditional on this actual seed and all
subsequent greedy admissions, has the explicitly truncated angular tail. -/
theorem greedy_tail (ν : Measure ℝ) (p : Prefix J) (target : J) (known : J → E) (axis azimuth : E)
    (hseed : p.seed.1 ≠ p.seed.2) (hpairs : ∀ q ∈ p.pairPool, q.1 ≠ q.2)
    (helig : eligible (nucleus p) p.remaining (p.previousEntrants ++ [target]))
    (hnew : target ∉ lastGroup p) {ρ : ℝ} (hρ : 0 < ρ)
    (hresult : resultant (lastGroup p) known = ρ • axis)
    (haxis : ⟪axis,axis⟫_ℝ = 1) (haz : ⟪azimuth,axis⟫_ℝ = 0) (cut : ℝ) :
    let R := region (pathRules p target known axis azimuth)
    (ProbabilityTheory.cond ν (pathWins p target known axis azimuth))
        {u | cut ≤ entryDrop p target known axis azimuth u} =
      ν (R ∩ Iic ((1+(previousLevel p known-cut)/ρ)/2)) / ν R := by
  dsimp only
  simp_rw [path_event p target known axis azimuth hseed hpairs helig,
    entrant_drop p target known axis azimuth hnew hresult haxis haz]
  exact selected_tail ν ρ (previousLevel p known) cut hρ _

end SokalDrop
