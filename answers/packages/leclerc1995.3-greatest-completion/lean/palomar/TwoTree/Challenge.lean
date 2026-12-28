module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace TwoTree

/-- An elimination order starts with an edge and adds one new vertex at a time. -/
abbrev Taxa : ℕ → Type
  | 0 => Bool
  | n+1 => Option (Taxa n)

abbrev Table (X : Type) := X → X → ℝ

instance taxaFinite : (n : ℕ) → Fintype (Taxa n)
  | 0 => inferInstanceAs (Fintype Bool)
  | n+1 => letI := taxaFinite n; inferInstanceAs (Fintype (Option (Taxa n)))

/-- Positive pair weights include the sum of all pair distances as a special case. -/
noncomputable def total {n} (weight d : Table (Taxa n)) : ℝ :=
  ∑ q : Taxa n × Taxa n, weight q.1 q.2 * d q.1 q.2

/-- Edge weights are in ordinary additive distance coordinates. -/
inductive Basis : (n : ℕ) → Type
  | base (weight : ℝ) : Basis 0
  | grow {n} (old : Basis n) (a b : Taxa n) (left right : ℝ) : Basis (n+1)

def Basis.edge : {n : ℕ} → (p : Basis n) → Taxa n → Taxa n → Prop
  | _, .base _, i, j => i ≠ j
  | _, .grow p _ _ _ _, some i, some j => p.edge i j
  | _, .grow _ a b _ _, none, some i | _, .grow _ a b _ _, some i, none => i = a ∨ i = b
  | _, .grow _ _ _ _ _, none, none => False

/-- The two attachment vertices already span an edge. -/
def Basis.valid : {n : ℕ} → Basis n → Prop
  | _, .base _ => True
  | _, .grow p a b _ _ => p.valid ∧ p.edge a b

def Basis.agrees : {n : ℕ} → (p : Basis n) → Table (Taxa n) → Prop
  | _, .base w, d => d false true = w
  | _, .grow p a b l r, d =>
    p.agrees (fun i j => d (some i) (some j)) ∧ d none (some a) = l ∧ d none (some b) = r

/-- In a tree function the four-point inequality is required at distinct taxa.
This allows signed pendant lengths, as in Leclerc and Makarenkov. -/
def TreeFn {X : Type} (d : Table X) : Prop :=
  (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧
  ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    d i j + d k l ≤ max (d i k + d j l) (d i l + d j k)

/-- Homogeneous coordinates put exponentiated edge weights off the diagonal and zero on it. -/
noncomputable def extend {X : Type} (h : Table X) (a b : X) (u v : ℝ) : Table (Option X)
  | some i, some j => h i j
  | none, none => 0
  | some i, none | none, some i => max (u * h b i) (v * h a i) / h a b

open Classical in
noncomputable def Basis.bracket : {n : ℕ} → (p : Basis n) → Table (Taxa n)
  | _, .base w, i, j => if i = j then 0 else Real.exp w
  | _, .grow p a b l r, i, j => extend p.bracket a b (Real.exp l) (Real.exp r) i j

/-- Real.log 0 = 0 supplies the distance diagonal. -/
noncomputable def Basis.fit {n : ℕ} (p : Basis n) : Table (Taxa n) :=
  fun i j => Real.log (p.bracket i j)

/-- Labels 0, n+1 and n in the ordered path on n+2 vertices. -/
def firstVertex : (n : ℕ) → Taxa n
  | 0 => false
  | n+1 => some (firstVertex n)

def lastVertex : (n : ℕ) → Taxa n
  | 0 => true
  | _+1 => none

def prevVertex : (n : ℕ) → Taxa n
  | 0 => false
  | n+1 => some (lastVertex n)

/-- The path and its distance-two chords, with respective weights 1 and 2. -/
def pathBasis : (n : ℕ) → Basis n
  | 0 => .base 1
  | n+1 => (pathBasis n).grow (lastVertex n) (prevVertex n) 1 2

/-- Unit path distance truncated at two. -/
def truncated (i j : ℕ) : ℕ := min (i - j + (j - i)) 2

def label : {n : ℕ} → Taxa n → ℕ
  | 0, false => 0
  | 0, true => 1
  | n+1, none => n+2
  | _+1, some i => label i

/-- The consecutive edges on labels 0 through n, each oriented towards its larger endpoint. -/
def consecutiveEdges (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n).image fun i => (i, i+1)

end TwoTree
-- END SHARED DEFINITIONS

namespace TwoTreeChallenge
open TwoTree

/-- Lemma 1. -/
theorem triangle_step {n} (p : Basis n) (hp : p.valid) {a b i : Taxa n}
    (edge : p.edge a b) (ha : a ≠ i) (hb : b ≠ i) (l r : ℝ) :
    (p.grow a b l r).fit none (some i) =
      max (l + p.fit b i) (r + p.fit a i) - p.fit a b := by
  sorry

/-- Theorem 1. -/
theorem greatest_fit {n} (p : Basis n) (hp : p.valid) :
    IsGreatest {d : Table (Taxa n) | TreeFn d ∧ p.agrees d} p.fit := by
  sorry

/-- Corollary 2. -/
theorem unique_optimizer {n} (p : Basis n) (hp : p.valid)
    (score : Table (Taxa n) → ℝ) (hs : StrictMono score)
    {d : Table (Taxa n)} (hd : TreeFn d) (he : p.agrees d) :
    score d ≤ score p.fit ∧ (score d = score p.fit ↔ d = p.fit) := by
  sorry

/-- Corollary 2, weighted version. -/
theorem weighted_optimizer {n} (p : Basis n) (hp : p.valid)
    (w : Table (Taxa n)) (hw : ∀ i j, 0 < w i j)
    {d : Table (Taxa n)} (hd : TreeFn d) (he : p.agrees d) :
    total w d ≤ total w p.fit ∧ (total w d = total w p.fit ↔ d = p.fit) := by
  sorry

/-- Corollary 3. -/
theorem lower_bounds_iff {n} (p : Basis n) (hp : p.valid) (lower : Table (Taxa n)) :
    (∃ d, TreeFn d ∧ p.agrees d ∧ lower ≤ d) ↔ lower ≤ p.fit := by
  sorry

/-- Corollary 4. -/
theorem uniform_certificate {n} (p : Basis n) (hp : p.valid) (obs : Table (Taxa n))
    (R : ℝ) (hfit : ∀ i j, |obs i j - p.fit i j| ≤ R)
    (a b : Taxa n) (hw : obs a b - p.fit a b = R) :
    IsLeast {r : ℝ | ∃ d, TreeFn d ∧ p.agrees d ∧ ∀ i j, |obs i j - d i j| ≤ r} R := by
  sorry

/-- Proposition 5(a). -/
theorem path_endpoint (n) :
    (pathBasis n).fit (lastVertex n) (firstVertex n) = (n : ℝ) + 1 ∧
    (pathBasis n).fit (prevVertex n) (firstVertex n) = n := by
  sorry

/-- Proposition 5(b). -/
theorem truncated_properties (i j k : ℕ) :
    truncated i j = truncated j i ∧ (truncated i j = 0 ↔ i = j) ∧
    truncated i j ≤ truncated i k + truncated k j ∧ truncated i j ≤ 2 ∧
    (truncated i j = 1 ↔ i+1 = j ∨ j+1 = i) := by
  sorry

/-- Proposition 5(b), measurements. -/
theorem path_samples (n) :
    (pathBasis n).agrees (fun i j => (truncated (label i) (label j) : ℝ)) := by
  sorry

/-- Proposition 5(b), MST certificate. -/
theorem path_cost (S : Finset (ℕ × ℕ)) (ho : ∀ q ∈ S, q.1 < q.2) :
    S.card ≤ ∑ q ∈ S, truncated q.1 q.2 ∧
    ((∑ q ∈ S, truncated q.1 q.2) = S.card ↔ ∀ q ∈ S, q.1 + 1 = q.2) := by
  sorry

/-- Proposition 5(b), unique minimum. -/
theorem unique_path_edges (n : ℕ) :
    (consecutiveEdges n).card = n ∧
    (∑ q ∈ consecutiveEdges n, truncated q.1 q.2) = n ∧
    ∀ S : Finset (ℕ × ℕ), S.card = n → (∀ q ∈ S, q.1 < q.2 ∧ q.2 ≤ n) →
      n ≤ ∑ q ∈ S, truncated q.1 q.2 ∧
      ((∑ q ∈ S, truncated q.1 q.2) = n ↔ S = consecutiveEdges n) := by
  sorry

/-- Proposition 5(c). -/
theorem path_overshoot (m : ℕ) :
    (pathBasis (m+1)).fit (lastVertex (m+1)) (firstVertex (m+1)) -
      (truncated 0 (m+2) : ℝ) = m := by
  sorry

end TwoTreeChallenge
