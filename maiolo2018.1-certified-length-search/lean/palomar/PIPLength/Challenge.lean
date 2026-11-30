import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace PIPLength

noncomputable section

abbrev Matching := Finset (ℕ × ℕ)

def IsRectMatching (m n : ℕ) (s : Matching) : Prop :=
  (∀ a ∈ s, a.1 < m ∧ a.2 < n) ∧
  (∀ a ∈ s, ∀ b ∈ s, a.1 < b.1 ↔ a.2 < b.2)

def IsMatching (n : ℕ) (s : Matching) : Prop := IsRectMatching n n s

-- C=0, A=1, T=2; the unused fourth nucleotide remains available.
def leftLetter (i : ℕ) : ℕ := if i = 0 then 0 else 1
def rightLetter (n j : ℕ) : ℕ := if j + 1 = n then 0 else 2
def endpoint (n : ℕ) : ℕ × ℕ := (0, n - 1)
def identities (n : ℕ) (s : Matching) : ℕ :=
  (s.filter fun a => leftLetter a.1 = rightLetter n a.2).card
def diagonal (p : ℕ) : Matching := (Finset.range p).image fun i => (i, i)

def pairWeight (g R : ℝ) (n i j : ℕ) : ℝ :=
  g ^ 2 * if leftLetter i = rightLetter n j then R else 1

-- g is each singleton intensity; a matched pair has intensity g² or R g².
def matchingScore (n : ℕ) (g R : ℝ) (s : Matching) : ℝ :=
  (g ^ (2 * (n - s.card)) * ∏ a ∈ s, pairWeight g R n a.1 a.2) /
    ((2 * n - s.card).factorial : ℝ)

def normalizedScore (n : ℕ) (R : ℝ) (s : Matching) : ℝ :=
  R ^ identities n s / ((2 * n - s.card).factorial : ℝ)

def lengthProfile (n : ℕ) (R : ℝ) (k : ℕ) : ℝ :=
  (if k = 2 * n - 1 then R else 1) / (k.factorial : ℝ)

def delayedR (n : ℕ) : ℝ :=
  2 * ((2 * n - 1).factorial : ℝ) / (n.factorial : ℝ)

-- A literal ordinary alignment path, built by appending one last column.
inductive GridPath : Type
  | nil : GridPath
  | pair (tail : GridPath) : GridPath
  | left (tail : GridPath) : GridPath
  | right (tail : GridPath) : GridPath

def GridPath.rows : GridPath → ℕ
  | .nil => 0
  | .pair p => p.rows + 1
  | .left p => p.rows + 1
  | .right p => p.rows

def GridPath.cols : GridPath → ℕ
  | .nil => 0
  | .pair p => p.cols + 1
  | .left p => p.cols
  | .right p => p.cols + 1

def GridPath.pairs : GridPath → Matching
  | .nil => ∅
  | .pair p => insert (p.rows, p.cols) p.pairs
  | .left p => p.pairs
  | .right p => p.pairs

def GridPath.columns : GridPath → ℕ
  | .nil => 0
  | .pair p => p.columns + 1
  | .left p => p.columns + 1
  | .right p => p.columns + 1

def GridPath.raw (N : ℕ) (g R : ℝ) : GridPath → ℝ
  | .nil => 1
  | .pair p => pairWeight g R N p.rows p.cols * p.raw N g R
  | .left p => g * p.raw N g R
  | .right p => g * p.raw N g R

def GridPath.score (N : ℕ) (g R : ℝ) (p : GridPath) : ℝ :=
  p.raw N g R / (p.columns.factorial : ℝ)

def GridPath.lefts (p : GridPath) : ℕ → GridPath
  | 0 => p
  | r + 1 => .left (p.lefts r)

def GridPath.rights (p : GridPath) : ℕ → GridPath
  | 0 => p
  | r + 1 => .right (p.rights r)

def diagonalPath : ℕ → GridPath
  | 0 => .nil
  | p + 1 => .pair (diagonalPath p)

def completionPath (p r : ℕ) : GridPath :=
  ((diagonalPath p).lefts r).rights r

def endpointPath (r : ℕ) : GridPath :=
  (GridPath.pair (GridPath.rights GridPath.nil r)).lefts r

def UnimodalOn (f : ℕ → ℝ) (lo hi : ℕ) : Prop :=
  ∃ mode, lo ≤ mode ∧ mode ≤ hi ∧
    (∀ i j, lo ≤ i → i ≤ j → j ≤ mode → f i ≤ f j) ∧
    (∀ i j, mode ≤ i → i ≤ j → j ≤ hi → f j ≤ f i)

-- Equal-rates four-state substitution transition matrix, with attenuation z.
def jc (z : ℝ) (a b : Fin 4) : ℝ :=
  if a = b then (1 + 3 * z) / 4 else (1 - z) / 4

def rootPairIntensity (ρ u v z₁ z₂ : ℝ) (a b : Fin 4) : ℝ :=
  ρ * u * v * ∑ r : Fin 4, (1 / 4 : ℝ) * jc z₁ r a * jc z₂ r b

def singletonIntensity (ρ u v : ℝ) : ℝ :=
  ρ * u * (1 - v) / 4 + ρ * (1 - u) / 4

def mismatchIntensity (ρ d z : ℝ) : ℝ := ρ * d * (1 - z) / 16
def matchIntensity (ρ d z : ℝ) : ℝ := ρ * d * (1 + 3 * z) / 16
def gapIntensity (ρ d : ℝ) : ℝ := ρ * (1 - d) / 4

def familyRho (R : ℝ) : ℝ := 8 / (R + 3)
def familyZ (R : ℝ) : ℝ := (R - 1) / (R + 3)
def familyG (R : ℝ) : ℝ := 1 / (R + 3)

-- Literal three-move alignment paths, used for the general stopping certificate.
inductive Alignment (α β : Type*) : List α → List β → Type _
  | nil : Alignment α β [] []
  | pair {x : List α} {y : List β} (a : α) (b : β)
      (tail : Alignment α β x y) : Alignment α β (a :: x) (b :: y)
  | left {x : List α} {y : List β} (a : α)
      (tail : Alignment α β x y) : Alignment α β (a :: x) y
  | right {x : List α} {y : List β} (b : β)
      (tail : Alignment α β x y) : Alignment α β x (b :: y)

structure Weights (α β : Type*) where
  pair : α → β → ℝ
  left : α → ℝ
  right : β → ℝ

def NonnegativeWeights {α β : Type*} (w : Weights α β) : Prop :=
  (∀ a b, 0 ≤ w.pair a b) ∧ (∀ a, 0 ≤ w.left a) ∧ (∀ b, 0 ≤ w.right b)

def Alignment.columns {α β : Type*} {x : List α} {y : List β} :
    Alignment α β x y → ℕ
  | .nil => 0
  | .pair _ _ t => t.columns + 1
  | .left _ t => t.columns + 1
  | .right _ t => t.columns + 1

def Alignment.raw {α β : Type*} (w : Weights α β) {x : List α} {y : List β} :
    Alignment α β x y → ℝ
  | .nil => 1
  | .pair a b t => w.pair a b * t.raw w
  | .left a t => w.left a * t.raw w
  | .right b t => w.right b * t.raw w

def Alignment.suffixScore {α β : Type*} (w : Weights α β)
    {x : List α} {y : List β} (a : Alignment α β x y) (k : ℕ) : ℝ :=
  a.raw w * (k.factorial : ℝ) / ((k + a.columns).factorial : ℝ)

def rawBest {α β : Type*} (w : Weights α β) : List α → List β → ℝ
  | [], [] => 1
  | a :: x, [] => w.left a * rawBest w x []
  | [], b :: y => w.right b * rawBest w [] y
  | a :: x, b :: y =>
      max (w.pair a b * rawBest w x y)
        (max (w.left a * rawBest w x (b :: y))
          (w.right b * rawBest w (a :: x) y))
termination_by x y => x.length + y.length

def suffixBound {α β : Type*} (w : Weights α β) (x : List α) (y : List β)
    (k : ℕ) : ℝ :=
  rawBest w x y * (k.factorial : ℝ) /
    ((k + max x.length y.length).factorial : ℝ)

-- The maximum certified contribution of paths that survive a given frontier.
-- The completed state contributes zero: only paths longer than h are bounded.
def frontierUpper {α β : Type*} (w : Weights α β) :
    ℕ → ℕ → List α → List β → ℝ
  | 0, k, x, y => if x.isEmpty && y.isEmpty then 0 else suffixBound w x y k
  | h + 1, k, [], [] => 0
  | h + 1, k, a :: x, [] =>
      w.left a / ((k + 1 : ℕ) : ℝ) * frontierUpper w h (k + 1) x []
  | h + 1, k, [], b :: y =>
      w.right b / ((k + 1 : ℕ) : ℝ) * frontierUpper w h (k + 1) [] y
  | h + 1, k, a :: x, b :: y =>
      max (w.pair a b / ((k + 1 : ℕ) : ℝ) * frontierUpper w h (k + 1) x y)
        (max (w.left a / ((k + 1 : ℕ) : ℝ) * frontierUpper w h (k + 1) x (b :: y))
          (w.right b / ((k + 1 : ℕ) : ℝ) * frontierUpper w h (k + 1) (a :: x) y))
termination_by h _ _ _ => h

end
end PIPLength
-- END SHARED DEFINITIONS

-- BEGIN SHARED DEFINITIONS
namespace PIPLength

noncomputable section

/-- Finite maximum with zero included, including the empty frontier. -/
def maxZero : List ℝ → ℝ
  | [] => 0
  | a :: as => max a (maxZero as)

structure FrontierEntry (α β : Type*) where
  left : List α
  right : List β
  weight : ℝ

def FrontierEntry.scale {α β : Type*} (c : ℝ) (e : FrontierEntry α β) :
    FrontierEntry α β := ⟨e.left, e.right, c * e.weight⟩

def FrontierEntry.key {α β : Type*} (e : FrontierEntry α β) : List α × List β :=
  (e.left, e.right)

def FrontierEntry.bound {α β : Type*} (w : Weights α β) (k : ℕ)
    (e : FrontierEntry α β) : ℝ :=
  e.weight * suffixBound w e.left e.right k

/-- Literal expansion over all legal prefixes of the requested length.
Completed states are omitted, because only longer completions need bounding. -/
def prefixFrontier {α β : Type*} (w : Weights α β) :
    ℕ → ℕ → List α → List β → List (FrontierEntry α β)
  | 0, k, x, y => if x.isEmpty && y.isEmpty then [] else [⟨x, y, 1⟩]
  | h + 1, k, [], [] => []
  | h + 1, k, a :: x, [] =>
      (prefixFrontier w h (k + 1) x []).map
        (FrontierEntry.scale (w.left a / ((k + 1 : ℕ) : ℝ)))
  | h + 1, k, [], b :: y =>
      (prefixFrontier w h (k + 1) [] y).map
        (FrontierEntry.scale (w.right b / ((k + 1 : ℕ) : ℝ)))
  | h + 1, k, a :: x, b :: y =>
      (prefixFrontier w h (k + 1) x y).map
        (FrontierEntry.scale (w.pair a b / ((k + 1 : ℕ) : ℝ))) ++
      ((prefixFrontier w h (k + 1) x (b :: y)).map
        (FrontierEntry.scale (w.left a / ((k + 1 : ℕ) : ℝ))) ++
      (prefixFrontier w h (k + 1) (a :: x) y).map
        (FrontierEntry.scale (w.right b / ((k + 1 : ℕ) : ℝ))))
termination_by h _ _ _ => h

def groupedValues {γ κ : Type*} [DecidableEq κ] (xs : List γ)
    (key : γ → κ) (value : γ → ℝ) (q : κ) : List ℝ :=
  (xs.filter fun a => decide (key a = q)).map value

def frontierStates {α β : Type*} [DecidableEq α] [DecidableEq β]
    (xs : List (FrontierEntry α β)) : List (List α × List β) :=
  (xs.map FrontierEntry.key).dedup

/-- The best prefix coefficient at a residual-input state. -/
def prefixBest {α β : Type*} [DecidableEq α] [DecidableEq β]
    (xs : List (FrontierEntry α β)) (q : List α × List β) : ℝ :=
  maxZero (groupedValues xs FrontierEntry.key FrontierEntry.weight q)

/-- One term per distinct residual state, exactly the forward-layer scan. -/
def forwardScan {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Weights α β) (k : ℕ) (xs : List (FrontierEntry α β)) : ℝ :=
  maxZero ((frontierStates xs).map fun q =>
    prefixBest xs q * suffixBound w q.1 q.2 k)

end
end PIPLength
-- END SHARED DEFINITIONS

namespace PIPLengthChallenge
open PIPLength
noncomputable section

/-- Lemma 2.1: finite JC pruning identity. -/
theorem jc_convolution (z₁ z₂ : ℝ) (a b : Fin 4) :
    (∑ r : Fin 4, (1 / 4 : ℝ) * jc z₁ r a * jc z₂ r b) =
      (1 / 4 : ℝ) * jc (z₁ * z₂) a b := by
  sorry

/-- Lemma 2.1: paired intensities. -/
theorem root_pair_closed (ρ u v z₁ z₂ : ℝ) (a b : Fin 4) :
    rootPairIntensity ρ u v z₁ z₂ a b =
      if a = b then matchIntensity ρ (u * v) (z₁ * z₂)
      else mismatchIntensity ρ (u * v) (z₁ * z₂) := by
  sorry

/-- Lemma 2.1: singleton intensity. -/
theorem singleton_closed (ρ u v : ℝ) :
    singletonIntensity ρ u v = gapIntensity ρ (u * v) := by
  sorry

/-- Lemma 2.1: total visible intensity. -/
theorem visible_intensity (ρ d z : ℝ) :
    4 * matchIntensity ρ d z + 12 * mismatchIntensity ρ d z +
      8 * gapIntensity ρ d = ρ * (2 - d) := by
  sorry

/-- Lemma 2.2: positive finite-rate realization. -/
theorem positive_rate_realization (d z : ℝ)
    (hd₀ : 0 < d) (hd₁ : d < 1) (hz₀ : 0 < z) (hz₁ : z < 1) :
    ∃ t s : ℝ, 0 < t ∧ 0 < s ∧
      Real.exp (-t) * Real.exp (-t) = d ∧
      Real.exp (-(s * t)) * Real.exp (-(s * t)) = z := by
  sorry

/-- Proposition 2.3: canonical parameters are interior. -/
theorem canonical_parameters (R : ℝ) (hR : 1 < R) :
    0 < familyRho R ∧ 0 < familyZ R ∧ familyZ R < 1 ∧ 0 < familyG R := by
  sorry

/-- Proposition 2.3: canonical contrast intensities. -/
theorem canonical_intensities (R : ℝ) (hR : R + 3 ≠ 0) :
    gapIntensity (familyRho R) (1 / 2) = familyG R ∧
    mismatchIntensity (familyRho R) (1 / 2) (familyZ R) = (familyG R) ^ 2 ∧
    matchIntensity (familyRho R) (1 / 2) (familyZ R) = R * (familyG R) ^ 2 := by
  sorry

/-- Proposition 2.3: continuous-time canonical realization. -/
theorem canonical_positive_model (R : ℝ) (hR : 1 < R) :
    0 < familyRho R ∧ 0 < familyG R ∧
    ∃ t s : ℝ, 0 < t ∧ 0 < s ∧
      Real.exp (-t) * Real.exp (-t) = (1 / 2 : ℝ) ∧
      Real.exp (-(s * t)) * Real.exp (-(s * t)) = familyZ R := by
  sorry

/-- Proposition 2.3: prescribed-ratio parameters are interior. -/
theorem prescribed_ratio_parameters (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hprod : ρ < r * (r + 1)) :
    0 < r / (r + 1) ∧ r / (r + 1) < 1 ∧
    0 < 1 - ρ / (r * (r + 1)) ∧ 1 - ρ / (r * (r + 1)) < 1 ∧
    1 < 4 * r * (r + 1) / ρ - 3 ∧ 0 < ρ / (4 * (r + 1)) := by
  sorry

/-- Proposition 2.3: prescribed-ratio intensities. -/
theorem prescribed_ratio_intensities (ρ r : ℝ)
    (hρ : ρ ≠ 0) (hr : r ≠ 0) (hr₁ : r + 1 ≠ 0) :
    gapIntensity ρ (r / (r + 1)) = ρ / (4 * (r + 1)) ∧
    mismatchIntensity ρ (r / (r + 1)) (1 - ρ / (r * (r + 1))) =
      (ρ / (4 * (r + 1))) ^ 2 ∧
    matchIntensity ρ (r / (r + 1)) (1 - ρ / (r * (r + 1))) =
      (4 * r * (r + 1) / ρ - 3) * (ρ / (4 * (r + 1))) ^ 2 := by
  sorry

/-- Proposition 2.3: unbounded contrast at fixed insertion/deletion ratio. -/
theorem prescribed_ratio_unbounded (ρ M : ℝ) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ ρ < r * (r + 1) ∧
      M < 4 * r * (r + 1) / ρ - 3 := by
  sorry

/-- Lemma 3.1: actual alignment paths induce ordered matchings. -/
theorem GridPath_matching (p : GridPath) : IsRectMatching p.rows p.cols p.pairs := by
  sorry

/-- Lemma 3.1: exact column count. -/
theorem GridPath_columns_add_pairs (p : GridPath) :
    p.columns + p.pairs.card = p.rows + p.cols := by
  sorry

/-- Lemma 3.1: actual path product factorization. -/
theorem GridPath_raw_factorization (p : GridPath) (N : ℕ) (g R : ℝ) :
    p.raw N g R = g ^ (p.rows + p.cols - 2 * p.pairs.card) *
      ∏ a ∈ p.pairs, pairWeight g R N a.1 a.2 := by
  sorry

/-- Lemma 3.1: original score equals matching score. -/
theorem GridPath_square_score {n : ℕ} (p : GridPath) (hx : p.rows = n)
    (hy : p.cols = n) (g R : ℝ) : p.score n g R = matchingScore n g R p.pairs := by
  sorry

/-- Lemma 3.1: literal diagonal witnesses. -/
theorem completionPath_data (p r : ℕ) :
    (completionPath p r).rows = p + r ∧ (completionPath p r).cols = p + r ∧
      (completionPath p r).pairs = diagonal p := by
  sorry

/-- Lemma 3.1: literal endpoint witness. -/
theorem endpointPath_data (r : ℕ) :
    (endpointPath r).rows = r + 1 ∧ (endpointPath r).cols = r + 1 ∧
      (endpointPath r).pairs = {(0, r)} := by
  sorry

/-- Lemma 3.2: identity pair forces a singleton matching. -/
theorem endpoint_forces_singleton {n : ℕ} {s : Matching} (hn : 1 ≤ n)
    (hs : IsMatching n s) (he : endpoint n ∈ s) : s = {endpoint n} := by
  sorry

/-- Lemma 3.2: full identity-count classification. -/
theorem identities_classification {n : ℕ} {s : Matching} (hn : 1 ≤ n)
    (hs : IsMatching n s) :
    identities n s = if s = {endpoint n} then 1 else 0 := by
  sorry

/-- Lemma 3.1: normalized score identity. -/
theorem matching_score_factorization {n : ℕ} {s : Matching} (hs : IsMatching n s)
    (g R : ℝ) : matchingScore n g R s = g ^ (2 * n) * normalizedScore n R s := by
  sorry

/-- Theorem 3.3: matching score optimum. -/
theorem exact_length_profile {n k : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (hk₁ : n ≤ k) (hk₂ : k ≤ 2 * n) (hR : 1 ≤ R) :
    IsGreatest {v : ℝ | ∃ s : Matching, IsMatching n s ∧
      2 * n - s.card = k ∧ normalizedScore n R s = v}
      (lengthProfile n R k) := by
  sorry

/-- Theorem 3.3: exact original alignment-path optimum at every length. -/
theorem exact_grid_path_profile {n k : ℕ} {R g : ℝ} (hn : 1 ≤ n)
    (hk₁ : n ≤ k) (hk₂ : k ≤ 2 * n) (hR : 1 ≤ R) (hg : 0 ≤ g) :
    IsGreatest {v : ℝ | ∃ a : GridPath, a.rows = n ∧ a.cols = n ∧
      a.columns = k ∧ a.score n g R = v}
      (g ^ (2 * n) * lengthProfile n R k) := by
  sorry

/-- Corollary 4.1: exact three-letter profile. -/
theorem profile_three (R : ℝ) :
    lengthProfile 3 R 3 = 1 / 6 ∧ lengthProfile 3 R 4 = 1 / 24 ∧
    lengthProfile 3 R 5 = R / 120 ∧ lengthProfile 3 R 6 = 1 / 720 := by
  sorry

/-- Corollary 4.1: failure of unimodality. -/
theorem three_not_unimodal {R : ℝ} (hR : 20 < R) :
    ¬UnimodalOn (lengthProfile 3 R) 3 6 := by
  sorry

/-- Corollary 4.1: unique global maximizing length. -/
theorem three_global_peak {R : ℝ} (hR : 20 < R) :
    ∀ k, 3 ≤ k → k ≤ 6 → k ≠ 5 →
      lengthProfile 3 R k < lengthProfile 3 R 5 := by
  sorry

/-- Corollary 4.1: exact loss ratio. -/
theorem first_drop_ratio (R : ℝ) :
    lengthProfile 3 R 5 / lengthProfile 3 R 3 = R / 20 := by
  sorry

/-- Corollary 4.1: unbounded first-decrease loss. -/
theorem first_drop_unbounded (C : ℝ) (hC : 0 < C) :
    ∃ R : ℝ, 20 < R ∧ ¬UnimodalOn (lengthProfile 3 R) 3 6 ∧
      C * lengthProfile 3 R 3 < lengthProfile 3 R 5 := by
  sorry

/-- Corollary 4.2: no fixed number of declines guarantees safety. -/
theorem no_fixed_patience (h : ℕ) (hh : 1 ≤ h) :
    ∃ n : ℕ, ∃ R : ℝ, 2 ≤ n ∧ 1 < R ∧
      (∀ j, j < h → lengthProfile n R (n + j + 1) < lengthProfile n R (n + j)) ∧
      lengthProfile n R (n + h + 1) = 2 * lengthProfile n R n := by
  sorry

/-- Corollary 4.2: delayed peak is uniquely global. -/
theorem hidden_peak_unique {n : ℕ} {R : ℝ} (hn : 2 ≤ n)
    (hR : ((2 * n - 1).factorial : ℝ) / (n.factorial : ℝ) < R) :
    ∀ k, n ≤ k → k ≤ 2 * n → k ≠ 2 * n - 1 →
      lengthProfile n R k < lengthProfile n R (2 * n - 1) := by
  sorry

/-- Lemma 5.1: suffix DP gives the exact raw maximum. -/
theorem rawBest_exact {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) (x : List α) (y : List β) :
    IsGreatest {v : ℝ | ∃ a : Alignment α β x y, a.raw w = v} (rawBest w x y) := by
  sorry

/-- Lemma 5.1: minimum suffix-column count. -/
theorem Alignment_lengths_le_columns {α β : Type*} {x : List α} {y : List β}
    (a : Alignment α β x y) : x.length ≤ a.columns ∧ y.length ≤ a.columns := by
  sorry

/-- Lemma 5.1: factorial-aware suffix bound. -/
theorem Alignment_suffix_bound {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) {x : List α} {y : List β}
    (a : Alignment α β x y) (k : ℕ) : a.suffixScore w k ≤ suffixBound w x y k := by
  sorry

/-- Theorem 5.2: coverage of every longer complete alignment. -/
theorem frontier_covers_all_longer {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) :
    ∀ (h k : ℕ) (x : List α) (y : List β) (a : Alignment α β x y),
      h < a.columns → a.suffixScore w k ≤ frontierUpper w h k x y := by
  sorry

/-- Theorem 5.2: certified stopping preserves the optimum. -/
theorem global_stopping_certificate {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) (h k : ℕ) (x : List α) (y : List β) (B : ℝ)
    (hcert : frontierUpper w h k x y ≤ B) :
    ∀ a : Alignment α β x y, h < a.columns → a.suffixScore w k ≤ B := by
  sorry

/-- Theorem 5.2: strict stopping excludes omitted ties. -/
theorem strict_stopping_certificate {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) (h k : ℕ) (x : List α) (y : List β) (B : ℝ)
    (hcert : frontierUpper w h k x y < B) :
    ∀ a : Alignment α β x y, h < a.columns → a.suffixScore w k < B := by
  sorry

/-- Proposition 5.3: literal expansion of the legal prefix frontier. -/
theorem frontier_expansion {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) :
    ∀ (h k : ℕ) (x : List α) (y : List β),
      frontierUpper w h k x y =
        maxZero ((prefixFrontier w h k x y).map (FrontierEntry.bound w (k + h))) := by
  sorry

/-- Proposition 5.3: finite maximum grouped by residual state. -/
theorem maxZero_group_by {γ κ : Type*} [DecidableEq κ]
    (xs : List γ) (key : γ → κ) (value : γ → ℝ) (tail : κ → ℝ)
    (keys : List κ) (hcover : ∀ a ∈ xs, key a ∈ keys)
    (htail : ∀ q, 0 ≤ tail q) :
    maxZero (xs.map fun a => value a * tail (key a)) =
      maxZero (keys.map fun q => maxZero (groupedValues xs key value q) * tail q) := by
  sorry

/-- Proposition 5.3: grouping the prefix frontier. -/
theorem frontier_grouping {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Weights α β) (hw : NonnegativeWeights w) (k : ℕ)
    (xs : List (FrontierEntry α β)) :
    maxZero (xs.map (FrontierEntry.bound w k)) = forwardScan w k xs := by
  sorry

/-- Proposition 5.3: exact forward-scan identity. -/
theorem frontier_scan {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Weights α β) (hw : NonnegativeWeights w) (h k : ℕ)
    (x : List α) (y : List β) :
    frontierUpper w h k x y =
      forwardScan w (k + h) (prefixFrontier w h k x y) := by
  sorry

/-- Proposition 5.3: the forward scan certifies every longer alignment. -/
theorem forward_scan_stopping_certificate {α β : Type*}
    [DecidableEq α] [DecidableEq β] (w : Weights α β)
    (hw : NonnegativeWeights w) (h : ℕ) (x : List α) (y : List β) (B : ℝ)
    (hcert : forwardScan w h (prefixFrontier w h 0 x y) ≤ B) :
    ∀ a : Alignment α β x y, h < a.columns → a.suffixScore w 0 ≤ B := by
  sorry

end
end PIPLengthChallenge
