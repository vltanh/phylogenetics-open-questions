module
public import AlignmentScores.Defs

public section
namespace AlignmentScores
open Finset Filter
attribute [local instance] Classical.propDecidable

theorem score_triangle {n d : ℕ} (a : Placement n d) (hn : 4 ≤ n) (hd : 0 < d) :
    0 ≤ colScore a ∧ colScore a ≤ pairRecall a ∧
      pairRecall a ≤ colScore a + (1 - colScore a) * ((n : ℝ) - 2) / n := by
  sorry

theorem score_topology_construction {n : ℕ}
    (t₀ t₁ : Tree n) (h₀ : t₀.valid) (h₁ : t₁.valid) (hn : 4 ≤ n)
    (c r ε : ℝ) (hc : 0 ≤ c) (hcr : c ≤ r)
    (hr : r ≤ c + (1 - c) * ((n : ℝ) - 2) / n) (he : 0 < ε) :
    ∃ (d : ℕ) (data : Fin n → Fin d → Fin 4) (a : Placement n d),
      0 < d ∧ |colScore a - c| < ε ∧ |pairRecall a - r| < ε ∧
      |pairPrecision a - r| < ε ∧
      UniqueMinTopology t₀ (fun t => alignmentParsimony t (gaplessColumns data)) ∧
      UniqueMinTopology t₁ (fun t => alignmentParsimony t (placedColumns data a)) ∧
      UniqueMinTopology t₀ (fun t => jcNegLogOpt t (gaplessColumns data)) ∧
      UniqueMinTopology t₁ (fun t => jcNegLogOpt t (placedColumns data a)) := by
  sorry

theorem constant_parsimony {n r : ℕ} (t : Tree n) (ht : t.valid)
    (f : Column n r) (x : Fin r) (hf : ∀ i, f i = none ∨ f i = some x) :
    siteParsimony t f = 0 := by
  sorry

theorem constant_padding_likelihood {n : ℕ} (t : Tree n) (ht : t.valid)
    (columns : List (Column n 4)) (x : Fin 4) (m₀ : ℕ) :
    ∃ (C : ℝ) (cutoff : ℕ), ∀ (m : ℕ) (boundary : List (Column n 4)),
      cutoff ≤ m → 3 ≤ m → boundary.length ≤ m₀ →
      (∀ f ∈ boundary, ∃ state, ∀ i, f i = none ∨ f i = some state) →
      |jcNegLogOpt t (List.replicate m ((fun _ => some x) : Column n 4) ++ columns ++ boundary)
        - (m : ℝ) * Real.log 4
        - (alignmentParsimony t columns : ℝ) * Real.log m|
        ≤ C * (1 + Real.log (Real.log m)) := by
  sorry

theorem split_error_bound {n r : ℕ} (t u : Tree n) (ht : t.valid) (hu : u.valid)
    (anchor : Fin n) (columns : List (Column n r)) (z : ℕ)
    (h : alignmentParsimony u columns ≤ alignmentParsimony t columns + z) :
    (∑ s ∈ (referenceSplits t anchor).filter (fun side => ¬ displays u side),
      supportCount columns s) ≤
      alignmentParsimony t columns - (columns.map observedLower).sum + z := by
  sorry

theorem pair_card (n : ℕ) : 2*(PairIndex n).card = n*(n-1) := by
  sorry

theorem single_outlier (n : ℕ) (hn : 4 ≤ n) (x : Fin n) :
    (((PairIndex n).filter (fun q => (q.1 = x ↔ q.2 = x))).card : ℝ) =
      ((n : ℝ)-2)/n * (PairIndex n).card := by
  sorry

theorem candidate_bounds {n d : ℕ} (a : Placement n d) :
    candidatePairs a ≤ d * (PairIndex n).card ∧
    d * (PairIndex n).card ≤ candidatePairs a + (a.width-d) * (PairIndex n).card := by
  sorry

theorem precision_dev {n d : ℕ} (a : Placement n d) (hd : 0 < d) (hn : 2 ≤ n) :
    |pairPrecision a - pairRecall a| ≤ ((a.width - d : ℕ) : ℝ) / d := by
  sorry

theorem missing_edge {n : ℕ} (t u : Tree n) (ht : t.valid) (hu : u.valid)
    (hn : 2 ≤ n) (diff : ¬ sameTopology t u) :
    ∃ C ∈ t.edgeClades, ¬ displays u C := by
  sorry

theorem binary_miss {n r : ℕ} (f : Column n r) (t : Tree n) (ht : t.valid) (hn : 2 ≤ n)
    (C : Finset (Fin n)) (full : C.Nonempty) (proper : ∃ i, i ∉ C)
    (a b : Fin r) (diff : a ≠ b) (hf : ∀ i, f i = some (if i ∈ C then a else b))
    (miss : ¬ displays t C) : 2 ≤ siteParsimony t f := by
  sorry

theorem simultaneous_construction {n : ℕ} (t₀ : Tree n) (h₀ : t₀.valid) (hn : 4 ≤ n) :
    ∃ G : ℕ → List (Column n 4), ∀ c r ε : ℝ, 0 ≤ c → c ≤ r →
      r ≤ c + (1-c) * ((n:ℝ)-2) / n → 0 < ε →
      ∀ᶠ m : ℕ in atTop, ∀ t₁ : Tree n, t₁.valid →
        ∃ (d : ℕ) (data : Fin n → Fin d → Fin 4) (a : Placement n d),
          gaplessColumns data = G m ∧ Function.Injective data ∧ m ≤ d ∧
          0 < d ∧ |colScore a - c| < ε ∧ |pairRecall a - r| < ε ∧
          |pairPrecision a - r| < ε ∧
          UniqueMinTopology t₀ (fun t => alignmentParsimony t (gaplessColumns data)) ∧
          UniqueMinTopology t₁ (fun t => alignmentParsimony t (placedColumns data a)) ∧
          UniqueMinTopology t₀ (fun t => jcNegLogOpt t (gaplessColumns data)) ∧
          UniqueMinTopology t₁ (fun t => jcNegLogOpt t (placedColumns data a)) := by
  sorry

theorem constant_padding_bound {n : ℕ} (t : Tree n) (columns : List (Column n 4))
    (x : Fin 4) (m₀ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (boundary : List (Column n 4)),
      1 ≤ m → boundary.length ≤ m₀ →
      (∀ f ∈ boundary, ∃ state, ∀ i, f i = none ∨ f i = some state) →
      |jcNegLogOpt t (List.replicate m ((fun _ => some x) : Column n 4) ++ columns ++ boundary)
        - (m : ℝ) * Real.log 4
        - (alignmentParsimony t columns : ℝ) * Real.log m| ≤ C := by
  sorry

theorem support_lower {n r : ℕ} (u : Tree n) (hu : u.valid) (anchor : Fin n)
    (columns : List (Column n r)) (S : Finset (Finset (Fin n)))
    (ok : ∀ C ∈ S, anchor ∈ C ∧ 2 ≤ C.card ∧ C.card ≤ n - 2 ∧ ¬ displays u C) :
    (∑ C ∈ S, supportCount columns C) + (columns.map observedLower).sum ≤
      alignmentParsimony u columns := by
  sorry

theorem missed_count {n r : ℕ} (t u : Tree n) (ht : t.valid) (hu : u.valid)
    (anchor : Fin n) (columns : List (Column n r)) (z w : ℕ)
    (h : alignmentParsimony u columns ≤ alignmentParsimony t columns + z)
    (weights : ∀ s ∈ referenceSplits t anchor, w ≤ supportCount columns s) :
    ((referenceSplits t anchor).filter (fun side => ¬ displays u side)).card * w ≤
      alignmentParsimony t columns - (columns.map observedLower).sum + z := by
  sorry

theorem missed_internal {n : ℕ} (t u : Tree n) (ht : t.valid) (hu : u.valid)
    (hn : 2 ≤ n) (anchor : Fin n) (diff : ¬ sameTopology t u) :
    ∃ C ∈ referenceSplits t anchor, ¬ displays u C := by
  sorry

theorem certified_topology {n r : ℕ} (t u : Tree n) (ht : t.valid) (hu : u.valid)
    (hn : 2 ≤ n) (anchor : Fin n) (columns : List (Column n r)) (z : ℕ)
    (h : alignmentParsimony u columns ≤ alignmentParsimony t columns + z)
    (margin : ∀ C ∈ referenceSplits t anchor,
      alignmentParsimony t columns - (columns.map observedLower).sum + z < supportCount columns C) :
    sameTopology t u := by
  sorry

theorem uniform_construction {n : ℕ} (t₀ : Tree n) (h₀ : t₀.valid) (hn : 4 ≤ n) :
    ∃ G : ℕ → List (Column n 4), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m : ℕ in atTop, ∀ c r : ℝ, 0 ≤ c → c ≤ r →
      r ≤ c + (1-c) * ((n:ℝ)-2) / n → ∀ t₁ : Tree n, t₁.valid →
        ∃ (d : ℕ) (data : Fin n → Fin d → Fin 4) (a : Placement n d),
          gaplessColumns data = G m ∧ Function.Injective data ∧ m ≤ d ∧
          0 < d ∧ |colScore a - c| < ε ∧ |pairRecall a - r| < ε ∧
          |pairPrecision a - r| < ε ∧
          UniqueMinTopology t₀ (fun t => alignmentParsimony t (gaplessColumns data)) ∧
          UniqueMinTopology t₁ (fun t => alignmentParsimony t (placedColumns data a)) ∧
          UniqueMinTopology t₀ (fun t => jcNegLogOpt t (gaplessColumns data)) ∧
          UniqueMinTopology t₁ (fun t => jcNegLogOpt t (placedColumns data a)) := by
  sorry

end AlignmentScores
