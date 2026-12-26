module
public import AlignmentScores.Main

public section
namespace AlignmentScores
open Finset Filter
attribute [local instance] Classical.propDecidable

theorem score_triangle {n d : ℕ} (a : Placement n d) (hn : 4 ≤ n) (hd : 0 < d) :
    0 ≤ colScore a ∧ colScore a ≤ pairRecall a ∧
      pairRecall a ≤ colScore a + (1 - colScore a) * ((n : ℝ) - 2) / n :=
  AlignmentScoresProof.score_triangle a hn hd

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
      UniqueMinTopology t₁ (fun t => jcNegLogOpt t (placedColumns data a)) :=
  AlignmentScoresProof.score_topology_construction t₀ t₁ h₀ h₁ hn c r ε hc hcr hr he

theorem constant_parsimony {n r : ℕ} (t : Tree n) (ht : t.valid)
    (f : Column n r) (x : Fin r) (hf : ∀ i, f i = none ∨ f i = some x) :
    siteParsimony t f = 0 :=
  AlignmentScoresProof.constant_parsimony t ht f x hf

theorem constant_padding_likelihood {n : ℕ} (t : Tree n) (ht : t.valid)
    (columns : List (Column n 4)) (x : Fin 4) (m₀ : ℕ) :
    ∃ (C : ℝ) (cutoff : ℕ), ∀ (m : ℕ) (boundary : List (Column n 4)),
      cutoff ≤ m → 3 ≤ m → boundary.length ≤ m₀ →
      (∀ f ∈ boundary, ∃ state, ∀ i, f i = none ∨ f i = some state) →
      |jcNegLogOpt t (List.replicate m ((fun _ => some x) : Column n 4) ++ columns ++ boundary)
        - (m : ℝ) * Real.log 4
        - (alignmentParsimony t columns : ℝ) * Real.log m|
        ≤ C * (1 + Real.log (Real.log m)) :=
  AlignmentScoresProof.constant_padding_likelihood t ht columns x m₀

theorem split_error_bound {n r : ℕ} (t u : Tree n) (ht : t.valid) (hu : u.valid)
    (anchor : Fin n) (columns : List (Column n r)) (z : ℕ)
    (h : alignmentParsimony u columns ≤ alignmentParsimony t columns + z) :
    (∑ s ∈ (referenceSplits t anchor).filter (fun side => ¬ displays u side),
      supportCount columns s) ≤
      alignmentParsimony t columns - (columns.map observedLower).sum + z :=
  AlignmentScoresProof.split_error_bound t u ht hu anchor columns z h

theorem pair_card (n : ℕ) : 2*(PairIndex n).card = n*(n-1) :=
  AlignmentScoresProof.pair_card n

theorem single_outlier (n : ℕ) (hn : 4 ≤ n) (x : Fin n) :
    (((PairIndex n).filter (fun q => (q.1 = x ↔ q.2 = x))).card : ℝ) =
      ((n : ℝ)-2)/n * (PairIndex n).card :=
  AlignmentScoresProof.single_outlier n hn x

theorem candidate_bounds {n d : ℕ} (a : Placement n d) :
    candidatePairs a ≤ d * (PairIndex n).card ∧
    d * (PairIndex n).card ≤ candidatePairs a + (a.width-d) * (PairIndex n).card :=
  AlignmentScoresProof.candidate_bounds a

theorem precision_dev {n d : ℕ} (a : Placement n d) (hd : 0 < d) (hn : 2 ≤ n) :
    |pairPrecision a - pairRecall a| ≤ ((a.width - d : ℕ) : ℝ) / d :=
  AlignmentScoresProof.precision_dev a hd hn

theorem missing_edge {n : ℕ} (t u : Tree n) (ht : t.valid) (hu : u.valid)
    (hn : 2 ≤ n) (diff : ¬ sameTopology t u) :
    ∃ C ∈ t.edgeClades, ¬ displays u C :=
  AlignmentScoresProof.missing_edge t u ht hu hn diff

theorem binary_miss {n r : ℕ} (f : Column n r) (t : Tree n) (ht : t.valid) (hn : 2 ≤ n)
    (C : Finset (Fin n)) (full : C.Nonempty) (proper : ∃ i, i ∉ C)
    (a b : Fin r) (diff : a ≠ b) (hf : ∀ i, f i = some (if i ∈ C then a else b))
    (miss : ¬ displays t C) : 2 ≤ siteParsimony t f :=
  AlignmentScoresProof.binary_miss f t ht hn C full proper a b diff hf miss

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
          UniqueMinTopology t₁ (fun t => jcNegLogOpt t (placedColumns data a)) :=
  AlignmentScoresProof.simultaneous_construction t₀ h₀ hn

theorem constant_padding_bound {n : ℕ} (t : Tree n) (columns : List (Column n 4))
    (x : Fin 4) (m₀ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (boundary : List (Column n 4)),
      1 ≤ m → boundary.length ≤ m₀ →
      (∀ f ∈ boundary, ∃ state, ∀ i, f i = none ∨ f i = some state) →
      |jcNegLogOpt t (List.replicate m ((fun _ => some x) : Column n 4) ++ columns ++ boundary)
        - (m : ℝ) * Real.log 4
        - (alignmentParsimony t columns : ℝ) * Real.log m| ≤ C :=
  AlignmentScoresProof.constant_padding_bound t columns x m₀

theorem support_lower {n r : ℕ} (u : Tree n) (hu : u.valid) (anchor : Fin n)
    (columns : List (Column n r)) (S : Finset (Finset (Fin n)))
    (ok : ∀ C ∈ S, anchor ∈ C ∧ 2 ≤ C.card ∧ C.card ≤ n - 2 ∧ ¬ displays u C) :
    (∑ C ∈ S, supportCount columns C) + (columns.map observedLower).sum ≤
      alignmentParsimony u columns :=
  AlignmentScoresProof.support_lower u hu anchor columns S ok

theorem missed_count {n r : ℕ} (t u : Tree n) (ht : t.valid) (hu : u.valid)
    (anchor : Fin n) (columns : List (Column n r)) (z w : ℕ)
    (h : alignmentParsimony u columns ≤ alignmentParsimony t columns + z)
    (weights : ∀ s ∈ referenceSplits t anchor, w ≤ supportCount columns s) :
    ((referenceSplits t anchor).filter (fun side => ¬ displays u side)).card * w ≤
      alignmentParsimony t columns - (columns.map observedLower).sum + z :=
  AlignmentScoresProof.missed_count t u ht hu anchor columns z w h weights

theorem missed_internal {n : ℕ} (t u : Tree n) (ht : t.valid) (hu : u.valid)
    (hn : 2 ≤ n) (anchor : Fin n) (diff : ¬ sameTopology t u) :
    ∃ C ∈ referenceSplits t anchor, ¬ displays u C :=
  AlignmentScoresProof.missed_internal t u ht hu hn anchor diff

theorem certified_topology {n r : ℕ} (t u : Tree n) (ht : t.valid) (hu : u.valid)
    (hn : 2 ≤ n) (anchor : Fin n) (columns : List (Column n r)) (z : ℕ)
    (h : alignmentParsimony u columns ≤ alignmentParsimony t columns + z)
    (margin : ∀ C ∈ referenceSplits t anchor,
      alignmentParsimony t columns - (columns.map observedLower).sum + z < supportCount columns C) :
    sameTopology t u :=
  AlignmentScoresProof.certified_topology t u ht hu hn anchor columns z h margin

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
          UniqueMinTopology t₁ (fun t => jcNegLogOpt t (placedColumns data a)) :=
  AlignmentScoresProof.uniform_construction t₀ h₀ hn

end AlignmentScores
