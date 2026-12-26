module

public import MissingGG.Score
public import MissingGG.Bins

@[expose] public section
namespace MissingGG
open scoped BigOperators

theorem compromise_self {J : Type*} (y : J → ℝ) (φ : ℝ)
    (hφ : 1+φ ≠ 0) : compromise y y φ = y := by
  funext j
  unfold compromise
  field_simp [hφ] <;> ring

/-- A deterministic identical observed and replicated histogram has zero loss.
This includes a stratum consisting of completely missing columns. -/
theorem deterministic_score_zero {Ω Λ J : Type*}
    [Fintype Ω] [Fintype Λ] [Fintype J]
    (P : Law Ω) (Q : Law Λ) (y : J → ℝ) (c ε φ : ℝ)
    (hφ : 1+φ ≠ 0) :
    score P (fun _ => y) Q (fun _ => y) c ε φ = 0 := by
  have hmP : mean P (fun _ => y) = y := by
    funext j
    exact expect_const P (y j)
  have hmQ : mean Q (fun _ => y) = y := by
    funext j
    exact expect_const Q (y j)
  rw [score, hmP, hmQ, compromise_self y φ hφ]
  simp only [entropyMoment, expect_const]
  ring

/-- Identical observed posterior predictive laws give identical mask-matched
scores for every fixed observed histogram law. Sum over fixed mask strata. -/
theorem masked_score_invariant {Ω Ω' Λ C J : Type*}
    [Fintype Ω] [Fintype Ω'] [Fintype Λ] [Fintype C] [Fintype J]
    [DecidableEq C]
    (P : Law Ω) (P' : Law Ω') (g : Ω → C) (g' : Ω' → C)
    (F : C → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (c ε φ : ℝ)
    (hp : ∀ z, (∑ ω, if g ω = z then P.weight ω else 0) =
      ∑ ω, if g' ω = z then P'.weight ω else 0) :
    score P (fun ω => F (g ω)) Q Y c ε φ =
      score P' (fun ω => F (g' ω)) Q Y c ε φ := by
  apply score_invariant P _ Q Y P' _ Q Y c ε φ
  · funext j
    exact expect_invariant_of_pushforward P P' g g' (fun z => F z j) hp
  · rfl
  · exact expect_invariant_of_pushforward P P' g g' (fun z => entropy ε (F z)) hp
  · rfl

end MissingGG
