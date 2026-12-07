module

public import ExactAMA.Defs

@[expose] public section

set_option autoImplicit false

namespace ExactAMAChallenge

open ExactAMA

theorem gap_baseline {R : Type} [Fintype R] (row : R → ℕ) (rowCount : ℕ)
    (input : ℕ → List R) (p : R → R → ℝ) (gap : R → ℕ → ℝ) (factor : ℝ)
    (a : Alignment R) (hrow : ∀ u, row u < rowCount)
    (hlabels : ∀ i, (input i).Nodup) (ha : valid row input a) :
    matchScore row p a + gapScore row rowCount gap factor a =
      allGap row rowCount gap factor + matchScore row (amaIncrement row p gap factor) a := by
  sorry

theorem paired_after_concat {R : Type} (block : R → ℕ) (count : ℕ)
    (a : Alignment R) (u v : R) (h : ∀ r, block r < count) :
    paired (splitThenConcatenate block count a) u v ↔
      paired a u v ∧ block u = block v := by
  sorry

theorem concat_preserves_order {R : Type} (row block : R → ℕ) (count : ℕ)
    (input : ℕ → List R) (a : Alignment R) (h : ∀ r, block r < count)
    (ha : valid row input a) (hr : ∀ i, ((input i).map block).Pairwise (· ≤ ·)) :
    valid row input (splitThenConcatenate block count a) := by
  sorry

theorem split_score_ge {R : Type} [Fintype R] (row block : R → ℕ)
    (count : ℕ) (w : R → R → ℝ) (a : Alignment R)
    (h : ∀ r, block r < count)
    (hw : ∀ u v, row u < row v → block u ≠ block v → w u v ≤ 0) :
    matchScore row w a ≤ matchScore row w (splitThenConcatenate block count a) := by
  sorry

theorem block_optimum {R : Type} [Fintype R] (row block : R → ℕ) (count : ℕ)
    (input : ℕ → List R) (w : R → R → ℝ) (family : ℕ → Alignment R)
    (h : ∀ r, block r < count) (hr : ∀ i, ((input i).map block).Pairwise (· ≤ ·))
    (hw : ∀ u v, row u < row v → block u ≠ block v → w u v ≤ 0)
    (hf : ∀ b < count, valid row (fun i => (input i).filter (fun r => block r == b)) (family b))
    (hopt : ∀ b < count, ∀ a, valid row (fun i => (input i).filter (fun r => block r == b)) a →
      matchScore row w a ≤ matchScore row w (family b)) :
    let best := (List.range count).flatMap family
    valid row input best ∧ ∀ a, valid row input a → matchScore row w a ≤ matchScore row w best := by
  sorry

theorem strongly_connected_same_rank {C : Type} (arc : C → C → Prop)
    (rank : C → ℕ) (x y : C) (h : ∀ u v, arc u v → rank u ≤ rank v)
    (hxy : Relation.ReflTransGen arc x y) (hyx : Relation.ReflTransGen arc y x) :
    rank x = rank y := by
  sorry

theorem forced_rank_eq_iff {C : Type} (arc : C → C → Prop) (u v : C) :
    (∀ rank : C → ℕ, (∀ x y, arc x y → rank x ≤ rank y) → rank u = rank v) ↔
      Relation.ReflTransGen arc u v ∧ Relation.ReflTransGen arc v u := by
  sorry

theorem omission_bound {A : Type} (kept removed : A → ℝ) (upper : ℝ)
    (opt reducedOpt : A)
    (hRemoved : ∀ a, removed a ≤ upper)
    (hScore : ∀ a, kept a + removed a ≤ kept opt + removed opt)
    (hKept : ∀ a, kept a ≤ kept reducedOpt) :
    0 ≤ (kept opt + removed opt) - (kept reducedOpt + removed reducedOpt) ∧
      (kept opt + removed opt) - (kept reducedOpt + removed reducedOpt) ≤
        upper - removed reducedOpt := by
  sorry

theorem false_pairs_monotone {A : Type} (tp fp : A → ℝ) (penalty1 penalty2 : ℝ)
    (a1 a2 : A) (hpenalty : penalty1 < penalty2)
    (h1 : ∀ a, tp a - penalty1 * fp a ≤ tp a1 - penalty1 * fp a1)
    (h2 : ∀ a, tp a - penalty2 * fp a ≤ tp a2 - penalty2 * fp a2) :
    fp a2 ≤ fp a1 := by
  sorry

theorem one_letter_mirkin (same : Bool) (truth : List Bool) (h : truth ≠ []) :
    oneLetterAMATerm same ((truth.filter id).length / (truth.length : ℝ)) =
      1 - (disagreements same truth : ℝ) / truth.length := by
  sorry

end ExactAMAChallenge
