module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace MarkerAggregation

open Finset

variable {T G : Type*} [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]

def Positive (x : T → ℝ) : Prop := ∀ i, 0 < x i

def SameRatios (A : Finset T) (x y : T → ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, x i * y j = y i * x j

def SameGlobal (x y : T → ℝ) : Prop := SameRatios univ x y

noncomputable def normalized (x : T → ℝ) (i : T) : ℝ := x i / ∑ j, x j

noncomputable def measured (A : Finset T) (w x : T → ℝ) (i : T) : ℝ :=
  if i ∈ A then w i * x i / ∑ j ∈ A, w j * x j else 0

noncomputable def localProfile (A : Finset T) (x : T → ℝ) (i j : T) : ℝ :=
  if i ∈ A ∧ j ∈ A then x i / x j else 0

noncomputable def encode (S : G → Finset T) (x : T → ℝ) : G → T → T → ℝ :=
  fun g => localProfile (S g) x

noncomputable def disagreements {B : Type*} (u v : G → B) : Finset G := by
  classical
  exact univ.filter (fun g => u g ≠ v g)

noncomputable def errorsOutside {B : Type*} (E : Finset G) (u v : G → B) : Finset G :=
  disagreements u v \ E

def Confusable {B : Type*} (u v : G → B) (r e : ℕ) : Prop :=
  ∃ E : Finset G, ∃ z : G → B,
    E.card ≤ e ∧ (errorsOutside E u z).card ≤ r ∧ (errorsOutside E v z).card ≤ r

noncomputable def boundary (S : G → Finset T) (A : Finset T) : Finset G :=
  univ.filter (fun g => (S g ∩ A).Nonempty ∧ (S g \ A).Nonempty)

def CutBound (S : G → Finset T) (k : ℕ) : Prop :=
  ∀ A : Finset T, A.Nonempty → A ≠ univ → k ≤ (boundary S A).card

def DistanceBound (S : G → Finset T) (k : ℕ) : Prop :=
  ∀ x y : T → ℝ, Positive x → Positive y → ¬ SameGlobal x y →
    k ≤ (disagreements (encode S x) (encode S y)).card

def RobustIdentifiable (S : G → Finset T) (r e : ℕ) : Prop :=
  ∀ x y : T → ℝ, Positive x → Positive y →
    Confusable (encode S x) (encode S y) r e → SameGlobal x y

def twoLevel (A : Finset T) (i : T) : ℝ := if i ∈ A then 2 else 1

/-- A path is an alternating taxon/marker walk; repeated markers are allowed
inside one certificate, but distinct decoder paths must have disjoint markers. -/
inductive MarkerPath (S : G → Finset T) : T → T → Type _
  | nil {a : T} : MarkerPath S a a
  | cons {a b c : T} (g : G) (ha : a ∈ S g) (hb : b ∈ S g)
      (tail : MarkerPath S b c) : MarkerPath S a c

namespace MarkerPath

@[match_pattern] abbrev nil' (S : G → Finset T) (a : T) : MarkerPath S a a := .nil

@[match_pattern] abbrev cons' {S : G → Finset T} (a b c : T) (g : G)
    (ha : a ∈ S g) (hb : b ∈ S g) (tail : MarkerPath S b c) : MarkerPath S a c :=
  .cons g ha hb tail

def markers {S : G → Finset T} {a b : T} : MarkerPath S a b → Finset G
  | .nil => ∅
  | .cons g _ _ tail => insert g tail.markers

noncomputable def product {S : G → Finset T} (z : G → T → T → ℝ) {a b : T} :
    MarkerPath S a b → ℝ
  | .nil => 1
  | .cons' u v _ g _ _ tail => z g u v * product z tail

end MarkerPath

def IsMajority {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℝ) (x : ℝ) : Prop := by
  classical
  exact Fintype.card I < 2 * (univ.filter (fun i => v i = x)).card

noncomputable def majorityValue {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℝ) : ℝ := by
  classical
  exact if h : ∃ x, IsMajority v x then Classical.choose h else 0

end MarkerAggregation
-- END SHARED DEFINITIONS

namespace MarkerAggregationChallenge

open MarkerAggregation Finset

variable {T G : Type*} [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]

/-- Lemma 1. -/
theorem calibrated_ratio (A : Finset T) (w x : T → ℝ)
    (hw : Positive w) (hx : Positive x) (i j : T) (hi : i ∈ A) (hj : j ∈ A) :
    (measured A w x i / w i) / (measured A w x j / w j) = x i / x j := by
  sorry

/-- Lemma 2. -/
theorem sameGlobal_iff_normalized_eq [Nonempty T] (x y : T → ℝ)
    (hx : Positive x) (hy : Positive y) :
    SameGlobal x y ↔ normalized x = normalized y := by
  sorry

/-- Theorem 3 lower bound. -/
theorem cut_subset_disagreements (S : G → Finset T) (x y : T → ℝ)
    (hx : Positive x) (hy : Positive y) (hne : ¬ SameGlobal x y) :
    ∃ A : Finset T, A.Nonempty ∧ A ≠ univ ∧
      boundary S A ⊆ disagreements (encode S x) (encode S y) := by
  sorry

/-- Theorem 3 attainment. -/
theorem twoLevel_distance (S : G → Finset T) (A : Finset T) :
    disagreements (encode S (fun _ => 1)) (encode S (twoLevel A)) = boundary S A := by
  sorry

/-- Theorem 3 nontriviality. -/
theorem twoLevel_not_same (A : Finset T) (ha : A.Nonempty) (hb : A ≠ univ) :
    ¬ SameGlobal (fun _ => 1) (twoLevel A) := by
  sorry

/-- Theorem 3. -/
theorem distanceBound_iff_cutBound (S : G → Finset T) (k : ℕ) :
    DistanceBound S k ↔ CutBound S k := by
  sorry

/-- Lemma 4. -/
theorem confusable_iff_distance_le {B : Type*} (u v : G → B) (r e : ℕ) :
    Confusable u v r e ↔ (disagreements u v).card ≤ 2 * r + e := by
  sorry

/-- Theorem 5. -/
theorem robust_iff_cut (S : G → Finset T) (r e : ℕ) :
    RobustIdentifiable S r e ↔ CutBound S (2 * r + e + 1) := by
  sorry

/-- Lemma 6(a). -/
theorem path_product_exact (S : G → Finset T) (x : T → ℝ) (hx : Positive x)
    {a b : T} (p : MarkerPath S a b) :
    MarkerPath.product (encode S x) p = x a / x b := by
  sorry

/-- Lemma 6(b). -/
theorem contaminated_paths_le {I : Type*} [Fintype I] [DecidableEq I]
    (sets : I → Finset G) (hdis : ∀ i j, i ≠ j → Disjoint (sets i) (sets j))
    (B : Finset G) :
    (univ.filter (fun i => ∃ g ∈ sets i, g ∈ B)).card ≤ B.card := by
  sorry

/-- Theorem 7. -/
theorem decoder_correct (S : G → Finset T) (x : T → ℝ) (hx : Positive x)
    (z : G → T → T → ℝ) (B E : Finset G) (r : ℕ) (hB : B.card ≤ r)
    (hz : ∀ g, g ∉ B → g ∉ E → z g = encode S x g)
    {a b : T} (paths : Fin (2 * r + 1) → MarkerPath S a b)
    (hdis : ∀ i j, i ≠ j → Disjoint (paths i).markers (paths j).markers)
    (herase : ∀ i, Disjoint (paths i).markers E) :
    majorityValue (fun i => MarkerPath.product z (paths i)) = x a / x b := by
  sorry

/-- Corollary 8. -/
theorem normalize_ratios (x : T → ℝ) (hx : Positive x) (root i : T) :
    normalized (fun j => x j / x root) i = normalized x i := by
  sorry

end MarkerAggregationChallenge
