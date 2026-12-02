module

public import ProgressiveCells.Main

open scoped BigOperators

@[expose] public section

namespace ProgressiveCellsChallenge

open ProgressiveCells

/-- Theorem 1. A feasible staged trace owns exactly the intersection of its decision cells. -/
theorem trace_region {d : ℕ} (S : StageSystem d) (valid : S.Valid)
    (trace : List ℕ) (feasible : S.Feasible trace) (domain : List (Constraint d))
    (point : Parameter d) :
    (inside domain point ∧ S.Runs trace point) ↔
      inside (domain ++ S.constraints trace) point := by
  exact ProgressiveCells.trace_region S valid trace feasible domain point

/-- Theorem 1. Restriction of a final labelled alignment determines all fixed-guide moves. -/
theorem fixed_guide_trace_injective {Alphabet : Type} (T : GuideTree Alphabet)
    (labeled : T.WellLabeled) (a b : MergeTrace) (out : Profile Alphabet)
    (ha : Realizes T a out) (hb : Realizes T b out) :
    a = b := by
  exact ProgressiveCells.fixed_guide_trace_injective T labeled a b out ha hb

/-- Lemma 1. A strict vertex counterexample has a witness inside the feasible segment. -/
theorem inward_probe {d : ℕ} (region : List (Constraint d))
    (gap : Score d) (v x : RationalParameter d)
    (relaxed : ∀ constraint ∈ region, 0 ≤ constraint.score.evaluate (realPoint v))
    (allowed : inside region (realPoint x)) (strictGap : 0 < gap.evaluate (realPoint v)) :
    ∃ t : ℚ, 0 < t ∧ t ≤ 1 ∧
      let probe : RationalParameter d := fun j => (1 - t) * v j + t * x j
      inside region (realPoint probe) ∧ 0 < gap.evaluate (realPoint probe) := by
  exact ProgressiveCells.inward_probe region gap v x relaxed allowed strictGap

/-- Lemma 1. If a competitor ties at a relative interior point, it ties on the face. -/
theorem face_ties {d : ℕ} (face : Set (Parameter d)) (candidateGap : Score d)
    (point : Parameter d) (relative : RelativePoint face point)
    (nonpositive : ∀ x ∈ face, candidateGap.evaluate x ≤ 0)
    (tied : candidateGap.evaluate point = 0) :
    ∀ x ∈ face, candidateGap.evaluate x = 0 := by
  exact ProgressiveCells.face_ties face candidateGap point relative nonpositive tied

/-- Theorem 2. Complete trace cells and a bounded rational merge-query transcript. -/
theorem refinement_certificate {d : ℕ} (S : StageSystem d) (valid : S.Valid)
    (domain : List (Constraint d)) (bounded : BoundedRegion domain)
    (weak : ∀ c ∈ domain, c.strict = false)
    (pick : List ℕ → RationalParameter d → ℕ) (oracle : OracleCorrect S pick) :
    let R := realizedTraceCount S domain
    ∃ (cells : List (List ℕ × List (Constraint d))) (queries : List (Probe d)),
      (cells.map Prod.fst).Nodup ∧
      (∀ t, t ∈ cells.map Prod.fst ↔ ∃ x, inside domain x ∧ S.Runs t x) ∧
      (∀ t region, (t, region) ∈ cells → ∀ x,
        inside region x ↔ inside domain x ∧ S.Runs t x) ∧
      (∀ t ∈ cells.map Prod.fst, ReportsTrace pick queries t) ∧
      queries.length ≤ 4 * S.steps * R * (R + 1)^2 *
          (domain.length + (S.steps + 1) * R + 1)^d := by
  exact ProgressiveCells.refinement_certificate S valid domain bounded weak pick oracle

end ProgressiveCellsChallenge
