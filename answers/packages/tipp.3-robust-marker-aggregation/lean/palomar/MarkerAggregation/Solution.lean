module

public import MarkerAggregation.Decoder

@[expose] public section

namespace MarkerAggregationChallenge

open MarkerAggregation Finset

variable {T G : Type*} [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]

/-- Lemma 1. -/
theorem calibrated_ratio (A : Finset T) (w x : T → ℝ)
    (hw : Positive w) (hx : Positive x) (i j : T) (hi : i ∈ A) (hj : j ∈ A) :
    (measured A w x i / w i) / (measured A w x j / w j) = x i / x j := by
  exact MarkerAggregation.calibrated_ratio A w x hw hx i j hi hj

/-- Lemma 2. -/
theorem sameGlobal_iff_normalized_eq [Nonempty T] (x y : T → ℝ)
    (hx : Positive x) (hy : Positive y) :
    SameGlobal x y ↔ normalized x = normalized y := by
  exact MarkerAggregation.sameGlobal_iff_normalized_eq x y hx hy

/-- Theorem 3 lower bound. -/
theorem cut_subset_disagreements (S : G → Finset T) (x y : T → ℝ)
    (hx : Positive x) (hy : Positive y) (hne : ¬ SameGlobal x y) :
    ∃ A : Finset T, A.Nonempty ∧ A ≠ univ ∧
      boundary S A ⊆ disagreements (encode S x) (encode S y) := by
  exact MarkerAggregation.cut_subset_disagreements S x y hx hy hne

/-- Theorem 3 attainment. -/
theorem twoLevel_distance (S : G → Finset T) (A : Finset T) :
    disagreements (encode S (fun _ => 1)) (encode S (twoLevel A)) = boundary S A := by
  exact MarkerAggregation.twoLevel_distance S A

/-- Theorem 3 nontriviality. -/
theorem twoLevel_not_same (A : Finset T) (ha : A.Nonempty) (hb : A ≠ univ) :
    ¬ SameGlobal (fun _ => 1) (twoLevel A) := by
  exact MarkerAggregation.twoLevel_not_same A ha hb

/-- Theorem 3. -/
theorem distanceBound_iff_cutBound (S : G → Finset T) (k : ℕ) :
    DistanceBound S k ↔ CutBound S k := by
  exact MarkerAggregation.distanceBound_iff_cutBound S k

/-- Lemma 4. -/
theorem confusable_iff_distance_le {B : Type*} (u v : G → B) (r e : ℕ) :
    Confusable u v r e ↔ (disagreements u v).card ≤ 2 * r + e := by
  exact MarkerAggregation.confusable_iff_distance_le u v r e

/-- Theorem 5. -/
theorem robust_iff_cut (S : G → Finset T) (r e : ℕ) :
    RobustIdentifiable S r e ↔ CutBound S (2 * r + e + 1) := by
  exact MarkerAggregation.robust_iff_cut S r e

/-- Lemma 6(a). -/
theorem path_product_exact (S : G → Finset T) (x : T → ℝ) (hx : Positive x)
    {a b : T} (p : MarkerPath S a b) :
    MarkerPath.product (encode S x) p = x a / x b := by
  exact MarkerAggregation.path_product_exact S x hx p

/-- Lemma 6(b). -/
theorem contaminated_paths_le {I : Type*} [Fintype I] [DecidableEq I]
    (sets : I → Finset G) (hdis : ∀ i j, i ≠ j → Disjoint (sets i) (sets j))
    (B : Finset G) :
    (univ.filter (fun i => ∃ g ∈ sets i, g ∈ B)).card ≤ B.card := by
  exact MarkerAggregation.contaminated_paths_le sets hdis B

/-- Theorem 7. -/
theorem decoder_correct (S : G → Finset T) (x : T → ℝ) (hx : Positive x)
    (z : G → T → T → ℝ) (B E : Finset G) (r : ℕ) (hB : B.card ≤ r)
    (hz : ∀ g, g ∉ B → g ∉ E → z g = encode S x g)
    {a b : T} (paths : Fin (2 * r + 1) → MarkerPath S a b)
    (hdis : ∀ i j, i ≠ j → Disjoint (paths i).markers (paths j).markers)
    (herase : ∀ i, Disjoint (paths i).markers E) :
    majorityValue (fun i => MarkerPath.product z (paths i)) = x a / x b := by
  exact MarkerAggregation.decoder_correct S x hx z B E r hB hz paths hdis herase

/-- Corollary 8. -/
theorem normalize_ratios (x : T → ℝ) (hx : Positive x) (root i : T) :
    normalized (fun j => x j / x root) i = normalized x i := by
  exact MarkerAggregation.normalize_ratios x hx root i

end MarkerAggregationChallenge
