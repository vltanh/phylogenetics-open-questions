module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace HillRarefaction

open scoped BigOperators

/-- Each label is the incoming edge; root label zero omits a stem. -/
inductive Tree (A : Type*) where
  | leaf (copies : ℕ) (label : A)
  | node (label : A) (left right : Tree A)

/-- Every copy is individually labelled, even when copies share a species. -/
def Obs {A : Type*} : Tree A → Type
  | .leaf n _ => Fin n
  | .node _ l r => Obs l ⊕ Obs r

instance obsFintype {A : Type*} (t : Tree A) : Fintype (Obs t) := by
  induction t with
  | leaf n a => exact inferInstanceAs (Fintype (Fin n))
  | node a l r il ir =>
      letI := il
      letI := ir
      exact inferInstanceAs (Fintype (Obs l ⊕ Obs r))

noncomputable instance obsDecidableEq {A : Type*} (t : Tree A) : DecidableEq (Obs t) :=
  Classical.decEq _

/-- The number of labelled observations, with no prescribed upper bound. -/
def population {A : Type*} : Tree A → ℕ
  | .leaf n _ => n
  | .node _ l r => population l + population r

/-- Product of node potentials evaluated at descendant sample counts. -/
noncomputable def weight {A R : Type*} [CommSemiring R] (f : A → ℕ → R) :
    (t : Tree A) → Finset (Obs t) → R
  | .leaf _ a, s => f a s.card
  | .node a l r, s => f a s.card * weight f l s.toLeft * weight f r s.toRight

/-- The dynamic program. Rows above the requested sample depth need not be stored. -/
noncomputable def table {A R : Type*} [CommSemiring R] (f : A → ℕ → R) :
    Tree A → ℕ → R
  | .leaf n a, k => (n.choose k : R) * f a k
  | .node a l r, k => f a k *
      ∑ i ∈ Finset.range (k + 1), table f l i * table f r (k - i)

/-- Uniform rarefaction numerator, independently defined on actual subsets. -/
noncomputable def subsetSum {A R : Type*} [CommSemiring R] (f : A → ℕ → R)
    (t : Tree A) (m : ℕ) : R :=
  ∑ s : Finset (Obs t), if s.card = m then weight f t s else 0

/-- Expectation under uniform sampling of m labelled observations. -/
noncomputable def expectation {A : Type*} (t : Tree A) (m : ℕ)
    (X : Finset (Obs t) → ℝ) : ℝ :=
  (∑ s : Finset (Obs t), if s.card = m then X s else 0) /
    (population t).choose m

/-- Variance as the second raw moment minus the squared first moment. -/
noncomputable def variance {A : Type*} (t : Tree A) (m : ℕ)
    (X : Finset (Obs t) → ℝ) : ℝ :=
  expectation t m (fun s => X s ^ 2) - (expectation t m X) ^ 2

/-- Additive edge-count functional. -/
noncomputable def energy {A : Type*} (g : A → ℕ → ℝ) :
    (t : Tree A) → Finset (Obs t) → ℝ
  | .leaf _ a, s => g a s.card
  | .node a l r, s => g a s.card + energy g l s.toLeft + energy g r s.toRight

/-- Zero is handled by the mathematical convention 0 log 0 = 0. -/
noncomputable def entropyTerm (m k : ℕ) : ℝ :=
  if k = 0 then 0 else -((k : ℝ) / m) * Real.log ((k : ℝ) / m)

/-- On an ultrametric tree of positive height H this is the phylogenetic Hill Dbar1. -/
noncomputable def hillOne (t : Tree ℝ) (H : ℝ) (m : ℕ)
    (s : Finset (Obs t)) : ℝ :=
  Real.exp (energy (fun l k => l / H * entropyTerm m k) t s)

/-- An exact formula for every real raw moment, evaluated numerically by the prototype. -/
noncomputable def hillOneMoment (t : Tree ℝ) (H r : ℝ) (m : ℕ) : ℝ :=
  table (fun l k => Real.exp (r * (l / H * entropyTerm m k))) t m /
    (population t).choose m

/-- An arbitrary nonnegative integer additive edge-count statistic. -/
noncomputable def natEnergy {A : Type*} (g : A → ℕ → ℕ) :
    (t : Tree A) → Finset (Obs t) → ℕ
  | .leaf _ a, s => g a s.card
  | .node a l r, s => g a s.card + natEnergy g l s.toLeft + natEnergy g r s.toRight

/-- Generic generating-function table for an additive integer statistic. -/
noncomputable def natTable {A : Type*} (g : A → ℕ → ℕ)
    (t : Tree A) (m : ℕ) : Polynomial ℕ :=
  table (fun a k => Polynomial.monomial (g a k) 1) t m

/-- Integer-scaled additive collision score sum_e L_e K_e^2. -/
noncomputable def score : (t : Tree ℕ) → Finset (Obs t) → ℕ
  | .leaf _ l, s => l * s.card ^ 2
  | .node l a b, s => l * s.card ^ 2 + score a s.toLeft + score b s.toRight

/-- Integer-scaled additive total sampled path length sum_e L_e K_e. -/
noncomputable def mass : (t : Tree ℕ) → Finset (Obs t) → ℕ
  | .leaf _ l, s => l * s.card
  | .node l a b, s => l * s.card + mass a s.toLeft + mass b s.toRight

/-- Equal root-to-tip height, allowing zero edge lengths and multifurcation binarization. -/
def Clock : Tree ℕ → ℕ → Prop
  | .leaf _ l, H => l = H
  | .node l a b, H => ∃ h, H = l + h ∧ Clock a h ∧ Clock b h

/-- A polynomial coefficient counts subsets with a given collision score. -/
noncomputable def scoreTable (t : Tree ℕ) (m : ℕ) : Polynomial ℕ :=
  table (fun l k => Polynomial.monomial (l * k ^ 2) 1) t m

/-- Linear evaluation of a score histogram at an arbitrary response, including reciprocals. -/
noncomputable def histogramMap (g : ℕ → ℝ) : Polynomial ℕ →+ ℝ where
  toFun p := p.sum fun k c => (c : ℝ) * g k
  map_zero' := by simp
  map_add' p q := by
    apply Polynomial.sum_add_index
    · intro k; simp
    · intro k a b; simp [Nat.cast_add, add_mul]

/-- On a positive-height clock tree and a nonempty sample, the denominator is positive. -/
noncomputable def hillTwo (t : Tree ℕ) (H m : ℕ)
    (s : Finset (Obs t)) : ℝ :=
  (H : ℝ) * (m : ℝ) ^ 2 / score t s

noncomputable def hillTwoMoment (t : Tree ℕ) (H m r : ℕ) : ℝ :=
  histogramMap (fun z => ((H : ℝ) * (m : ℝ) ^ 2 / z) ^ r) (scoreTable t m) /
    (population t).choose m

/-- Number of nodes, including leaves. -/
def nodes {A : Type*} : Tree A → ℕ
  | .leaf _ _ => 1
  | .node _ l r => nodes l + nodes r + 1

/-- A conservative scalar-operation budget for computing all rows 0,...,m.
A node uses at most (m+1)^2 pair products, the same number of additions,
and m+1 applications of its potential. Leaf binomial/potential tables are precomputed. -/
def work {A : Type*} : Tree A → ℕ → ℕ
  | .leaf _ _, m => m + 1
  | .node _ l r, m => work l m + work r m + 3 * (m + 1) ^ 2

end HillRarefaction
-- END SHARED DEFINITIONS
