import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic

-- Deliberate challenge placeholders only.
-- BEGIN SHARED DEFINITIONS
namespace StarLS

noncomputable section

open scoped BigOperators

def dot {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ := ∑ i, u i * v i

def sqNorm {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ := dot u u

def combination {ι κ : Type*} [Fintype κ]
    (g : κ → ι → ℝ) (t : κ → ℝ) : ι → ℝ := fun i => ∑ j, t j * g j i

/-- Zero is a least-squares minimizer over the nonnegative span of `g`. -/
def ZeroOptimal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι → ℝ) (g : κ → ι → ℝ) : Prop :=
  ∀ t : κ → ℝ, (∀ j, 0 ≤ t j) →
    sqNorm r ≤ sqNorm (fun i => r i - combination g t i)

/-- Inner product on unordered pairs. The diagonal is ignored. -/
def pairDot {α : Type*} [Fintype α] [DecidableEq α]
    (u v : α → α → ℝ) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else u i j * v i j) / 2

def loss {α : Type*} [Fintype α] [DecidableEq α]
    (d q : α → α → ℝ) : ℝ :=
  pairDot (fun i j => d i j - q i j) (fun i j => d i j - q i j)

def star {α : Type*} (p : α → ℝ) : α → α → ℝ := fun i j => p i + p j

def cut {α : Type*} [DecidableEq α] (s : Finset α) : α → α → ℝ :=
  fun i j => if (i ∈ s ↔ j ∈ s) then 0 else 1

/-- The four cells are A∩B, A∩Bᶜ, Aᶜ∩B, Aᶜ∩Bᶜ. -/
abbrev Blocks (x y z w : ℕ) := (Fin x ⊕ Fin y) ⊕ (Fin z ⊕ Fin w)

def cell {x y z w : ℕ} : Blocks x y z w → Fin 4
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr _) => 1
  | Sum.inr (Sum.inl _) => 2
  | Sum.inr (Sum.inr _) => 3

def masses (x y z w : ℝ) : Fin 4 → ℝ := ![x, y, z, w]

/-- Grouped unordered-pair inner product; the second sum removes diagonal pairs. -/
def blockDot (m : Fin 4 → ℝ) (u v : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ((∑ i, ∑ j, m i * m j * u i j * v i j) -
    ∑ i, m i * u i i * v i i) / 2

def sideA : Fin 4 → Bool := ![true, true, false, false]
def sideB : Fin 4 → Bool := ![true, false, true, false]

def blockCut (s : Fin 4 → Bool) (i j : Fin 4) : ℝ := if s i = s j then 0 else 1

def aPendant (x y z w : ℝ) (i : Fin 4) : ℝ :=
  let n := x + y + z + w
  let a := x + y
  ((if sideA i then n - a else a) - a * (n-a) / (n-1)) / (n-2)

def bPendant (x y z w : ℝ) (i : Fin 4) : ℝ :=
  let n := x + y + z + w
  let b := x + z
  ((if sideB i then n - b else b) - b * (n-b) / (n-1)) / (n-2)

def residualA (x y z w : ℝ) (i j : Fin 4) : ℝ :=
  blockCut sideA i j - aPendant x y z w i - aPendant x y z w j

def residualB (x y z w : ℝ) (i j : Fin 4) : ℝ :=
  blockCut sideB i j - bPendant x y z w i - bPendant x y z w j

def crossingNumerator (x y z w : ℝ) : ℝ :=
  2 * ((x*w-y*z)^2 - x*w*(x+w-1) - y*z*(y+z-1))

def crossingGram (x y z w : ℝ) : ℝ :=
  crossingNumerator x y z w / ((x+y+z+w-1)*(x+y+z+w-2))

def trueCentral : Finset (Fin 8) := {0, 1, 2, 3}
def wrongCentral : Finset (Fin 8) := {0, 4, 5, 6}

def trueTwigs (i j : Fin 8) : ℝ :=
  cut {0, 1} i j + cut {2, 3} i j + cut {4, 5} i j + cut {6, 7} i j

def wrongTwigs (i j : Fin 8) : ℝ :=
  cut {0, 4} i j + cut {5, 6} i j + cut {1, 2} i j + cut {3, 7} i j

def trueData (e : ℝ) (i j : Fin 8) : ℝ :=
  2 + cut trueCentral i j + e * trueTwigs i j

def wrongData (e : ℝ) (i j : Fin 8) : ℝ :=
  5/2 + (1/8 : ℝ) * cut wrongCentral i j + e * wrongTwigs i j

def starPendant (e : ℝ) : ℝ := (9 + 6*e)/7

def starValue (e : ℝ) : ℝ := 16*(6*e^2+4*e+3)/7
def wrongValue (e : ℝ) : ℝ := (128*e^2+36*e+27)/4
def improvement (e : ℝ) : ℝ := (3+4*e-512*e^2)/28

def trueSplits : Finset (Finset (Fin 8)) :=
  {trueCentral, {0, 1}, {2, 3}, {4, 5}, {6, 7}}
def wrongSplits : Finset (Finset (Fin 8)) :=
  {wrongCentral, {0, 4}, {5, 6}, {1, 2}, {3, 7}}

def compatible (s t : Finset (Fin 8)) : Prop :=
  Disjoint s t ∨ s ⊆ t ∨ t ⊆ s ∨ s ∪ t = Finset.univ

def resolved (s : Finset (Finset (Fin 8))) : Prop :=
  s.card = 5 ∧ (∀ a ∈ s, 2 ≤ a.card ∧ a.card ≤ 6) ∧
    (∀ a ∈ s, ∀ b ∈ s, compatible a b)

/-- A concrete binary metric tree. Root degree two is suppressed for its unrooted tree. -/
inductive MetricTree where
  | leaf : Fin 8 → MetricTree
  | fork : ℝ → MetricTree → ℝ → MetricTree → MetricTree

def leaves : MetricTree → Finset (Fin 8)
  | .leaf i => {i}
  | .fork _ l _ r => leaves l ∪ leaves r

def positiveTree : MetricTree → Prop
  | .leaf _ => True
  | .fork a l b r => 0 < a ∧ 0 < b ∧ Disjoint (leaves l) (leaves r) ∧
      positiveTree l ∧ positiveTree r

def rootDistance : MetricTree → Fin 8 → ℝ
  | .leaf _, _ => 0
  | .fork a l b r, i => if i ∈ leaves l then a + rootDistance l i
      else b + rootDistance r i

def treeDistance : MetricTree → Fin 8 → Fin 8 → ℝ
  | .leaf _, _, _ => 0
  | .fork a l b r, i, j =>
      if i ∈ leaves l then
        if j ∈ leaves l then treeDistance l i j
        else a + rootDistance l i + b + rootDistance r j
      else
        if j ∈ leaves l then b + rootDistance r i + a + rootDistance l j
        else treeDistance r i j

def cherry (p : ℝ) (i j : Fin 8) : MetricTree := .fork p (.leaf i) p (.leaf j)

def trueTree (e : ℝ) : MetricTree :=
  .fork (1/2) (.fork e (cherry 1 0 1) e (cherry 1 2 3))
    (1/2) (.fork e (cherry 1 4 5) e (cherry 1 6 7))

def wrongTree (e : ℝ) : MetricTree :=
  .fork (1/16) (.fork e (cherry (5/4) 0 4) e (cherry (5/4) 5 6))
    (1/16) (.fork e (cherry (5/4) 1 2) e (cherry (5/4) 3 7))

end

end StarLS
-- END SHARED DEFINITIONS

namespace StarLSChallenge

open StarLS
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem zeroOptimal_iff (r : ι → ℝ) (g : κ → ι → ℝ) :
    ZeroOptimal r g ↔ ∀ j, dot r (g j) ≤ 0 := by
  sorry

theorem orthogonal_nuisance_iff (r : ι → ℝ) (g : κ → ι → ℝ) :
    (∀ u : ι → ℝ, dot r u = 0 → ∀ t : κ → ℝ, (∀ j, 0 ≤ t j) →
      sqNorm r ≤ sqNorm (fun i => r i - (u i + combination g t i))) ↔
      ∀ j, dot r (g j) ≤ 0 := by
  sorry

theorem grouped_pairDot (x y z w : ℕ) (u v : Fin 4 → Fin 4 → ℝ) :
    pairDot (fun i j : Blocks x y z w => u (cell i) (cell j))
      (fun i j : Blocks x y z w => v (cell i) (cell j)) =
    blockDot (masses x y z w) u v := by
  sorry

theorem residualA_rows (x y z w : ℝ) (hn : 2 < x+y+z+w) (i : Fin 4) :
    (∑ j, masses x y z w j * residualA x y z w i j) -
      residualA x y z w i i = 0 := by
  sorry

theorem residualB_rows (x y z w : ℝ) (hn : 2 < x+y+z+w) (i : Fin 4) :
    (∑ j, masses x y z w j * residualB x y z w i j) -
      residualB x y z w i i = 0 := by
  sorry

theorem labelled_split_gram (x y z w : ℕ) (hn : 2 < (x+y+z+w : ℕ)) :
    pairDot
      (fun i j : Blocks x y z w => residualA x y z w (cell i) (cell j))
      (fun i j : Blocks x y z w => residualB x y z w (cell i) (cell j)) =
      crossingGram x y z w := by
  sorry

theorem labelled_split_score (x y z w : ℕ) (hn : 2 < (x+y+z+w : ℕ)) :
    pairDot
      (fun i j : Blocks x y z w => residualA x y z w (cell i) (cell j))
      (fun i j : Blocks x y z w => blockCut sideB (cell i) (cell j)) =
      crossingGram x y z w := by
  sorry

theorem crossing_nonpositive_small (x y z w : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w)
    (hn : x+y+z+w ≤ 7) : crossingGram x y z w ≤ 0 := by
  sorry

theorem crossing_positive_iff (x y z w : ℝ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w) :
    0 < crossingGram x y z w ↔
      x*w*(x+w-1) + y*z*(y+z-1) < (x*w-y*z)^2 := by
  sorry

theorem crossing_zero_iff (x y z w : ℝ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w) :
    crossingGram x y z w = 0 ↔
      (x*w-y*z)^2 = x*w*(x+w-1) + y*z*(y+z-1) := by
  sorry

theorem crossing_negative_iff (x y z w : ℝ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w) :
    crossingGram x y z w < 0 ↔
      (x*w-y*z)^2 < x*w*(x+w-1) + y*z*(y+z-1) := by
  sorry

theorem crossing_positive_all_orders (m : ℕ) (hm : 3 ≤ m) :
    0 < crossingGram 1 3 m 1 := by
  sorry

theorem split_systems_valid :
    resolved trueSplits ∧ resolved wrongSplits ∧
      (∀ a ∈ trueSplits, ∀ b ∈ wrongSplits, a ≠ b ∧ a ≠ Finset.univ \ b) := by
  sorry

theorem trees_positive (e : ℝ) (he : 0 < e) :
    positiveTree (trueTree e) ∧ positiveTree (wrongTree e) ∧
      leaves (trueTree e) = Finset.univ ∧ leaves (wrongTree e) = Finset.univ := by
  sorry

theorem star_decomposition (e : ℝ) (p : Fin 8 → ℝ) :
    loss (trueData e) (star p) = starValue e +
      6 * (∑ i, (p i - starPendant e)^2) +
      (∑ i, (p i - starPendant e))^2 := by
  sorry

theorem candidate_score (e : ℝ) :
    loss (trueData e) (wrongData e) = wrongValue e := by
  sorry

theorem metric_tree_counterexample (e : ℝ) (he : 0 < e) (hsmall : e ≤ 1/16)
    (p : Fin 8 → ℝ) :
    loss (treeDistance (trueTree e)) (treeDistance (wrongTree e)) + 5/112 ≤
      loss (treeDistance (trueTree e)) (star p) := by
  sorry

theorem improvement_iff (e : ℝ) :
    loss (trueData e) (wrongData e) <
      loss (trueData e) (star (fun _ => starPendant e)) ↔
      512*e^2-4*e-3 < 0 := by
  sorry

theorem rational_witness :
    starValue (1/100) = 30406/4375 ∧
    wrongValue (1/100) = 4277/625 ∧
    improvement (1/100) = 467/4375 := by
  sorry

end StarLSChallenge
