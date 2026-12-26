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

instance obsFintype {A : Type*} : (t : Tree A) → Fintype (Obs t)
  | .leaf n _ => inferInstanceAs (Fintype (Fin n))
  | .node _ l r =>
      letI := obsFintype l
      letI := obsFintype r
      inferInstanceAs (Fintype (Obs l ⊕ Obs r))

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

-- BEGIN SHARED PACKED DEFINITIONS
namespace HillRarefaction

/-- Sum of all integer-scaled edge lengths. -/
def totalLength : Tree ℕ → ℕ
  | .leaf _ l => l
  | .node l a b => l + totalLength a + totalLength b

/-- Every observation has positive distance from the base. Empty leaves do not
impose a condition. This allows unequal depths and zero-length internal edges. -/
def PositivePaths : Tree ℕ → Prop
  | .leaf n l => n = 0 ∨ 0 < l
  | .node l a b => 0 < l ∨ (PositivePaths a ∧ PositivePaths b)

/-- One digit stores the collision score and the other the total sampled depth. -/
noncomputable def packedScore (B : ℕ) (t : Tree ℕ) (s : Finset (Obs t)) : ℕ :=
  B * mass t s + score t s

/-- A sample-independent base strictly larger than every size-m collision score. -/
def packedBase (t : Tree ℕ) (m : ℕ) : ℕ := totalLength t * m ^ 2 + 1

/-- The same pruning algorithm with the additive packed edge score. -/
noncomputable def packedTable (B : ℕ) (t : Tree ℕ) (m : ℕ) : Polynomial ℕ :=
  natTable (fun l k => l * (B * k + k ^ 2)) t m

/-- Chao--Chiu--Jost mean phylogenetic diversity of order two on a nonclock
tree: the sample mean depth (mass/m) divided by its collision sum (score/m²). -/
noncomputable def hillTwoGeneral (t : Tree ℕ) (m : ℕ)
    (s : Finset (Obs t)) : ℝ := (m : ℝ) * mass t s / score t s

/-- Exact moments of the sample-normalized statistic, extracted from a single
packed histogram. The division and remainder here are natural-number operations. -/
noncomputable def hillTwoGeneralMoment (t : Tree ℕ) (m r : ℕ) : ℝ :=
  let B := packedBase t m
  histogramMap (fun z => ((m : ℝ) * (z / B : ℕ) / (z % B : ℕ)) ^ r)
    (packedTable B t m) / (population t).choose m

end HillRarefaction
-- END SHARED PACKED DEFINITIONS

-- BEGIN SHARED CONDITIONED DEFINITIONS
namespace HillRarefaction

open scoped BigOperators

/-- Mark total sampled path length while retaining arbitrary real edge weights. -/
noncomputable def massMarkedTable (f : ℕ → ℕ → ℝ) (t : Tree ℕ) (m : ℕ) : Polynomial ℝ :=
  table (fun l k => Polynomial.monomial (l * k) (f l k)) t m

/-- Order one normalized by the actual sample mean root distance mass/m. -/
noncomputable def hillOneGeneral (t : Tree ℕ) (m : ℕ) (s : Finset (Obs t)) : ℝ :=
  Real.exp (energy (fun (l : ℕ) k => (l : ℝ) * m / mass t s * entropyTerm m k) t s)

/-- Condition on each attainable integer total path length, then sum its coefficient. -/
noncomputable def hillOneGeneralMoment (t : Tree ℕ) (m : ℕ) (r : ℝ) : ℝ :=
  (∑ a ∈ Finset.range (totalLength t * m + 1),
    (massMarkedTable
      (fun l k => Real.exp (r * ((l : ℝ) * m / a * entropyTerm m k))) t m).coeff a) /
    (population t).choose m

end HillRarefaction
-- END SHARED CONDITIONED DEFINITIONS

namespace HillRarefactionChallenge

open HillRarefaction hiding Tree
local notation "Tree" => HillRarefaction.Tree
open scoped BigOperators

theorem card_obs {A : Type*} (t : Tree A) : Fintype.card (Obs t) = population t := by
  sorry

theorem table_correct {A R : Type*} [CommSemiring R] (f : A → ℕ → R)
    (t : Tree A) (m : ℕ) : table f t m = subsetSum f t m := by
  sorry

theorem subset_count {A : Type*} (t : Tree A) (m : ℕ) :
    (∑ s : Finset (Obs t), if s.card = m then (1 : ℝ) else 0) =
      ((population t).choose m : ℝ) := by
  sorry

theorem normalizer_pos {A : Type*} (t : Tree A) (m : ℕ) (hm : m ≤ population t) :
    (0 : ℝ) < (population t).choose m := by
  sorry

theorem exponential_moment {A : Type*} (g : A → ℕ → ℝ) (r : ℝ)
    (t : Tree A) (m : ℕ) :
    table (fun a k => Real.exp (r * g a k)) t m / (population t).choose m =
      expectation t m (fun s => Real.exp (r * energy g t s)) := by
  sorry

theorem hill_one_moment_exact (t : Tree ℝ) (H r : ℝ) (m : ℕ) :
    hillOneMoment t H r m = expectation t m (fun s => (hillOne t H m s) ^ r) := by
  sorry

theorem hill_one_variance_exact (t : Tree ℝ) (H : ℝ) (m : ℕ) :
    variance t m (hillOne t H m) =
      hillOneMoment t H 2 m - (hillOneMoment t H 1 m) ^ 2 := by
  sorry

theorem nat_table_exact {A : Type*} (g : A → ℕ → ℕ) (t : Tree A) (m : ℕ) :
    natTable g t m = ∑ s : Finset (Obs t),
      if s.card = m then Polynomial.monomial (natEnergy g t s) 1 else 0 := by
  sorry

theorem nat_response_exact {A : Type*} (g : A → ℕ → ℕ)
    (t : Tree A) (m : ℕ) (f : ℕ → ℝ) :
    histogramMap f (natTable g t m) / (population t).choose m =
      expectation t m (fun s => f (natEnergy g t s)) := by
  sorry

theorem score_table_exact (t : Tree ℕ) (m : ℕ) :
    scoreTable t m = ∑ s : Finset (Obs t),
      if s.card = m then Polynomial.monomial (score t s) 1 else 0 := by
  sorry

theorem score_coefficient_exact (t : Tree ℕ) (m z : ℕ) :
    (scoreTable t m).coeff z =
      ∑ s : Finset (Obs t), if s.card = m ∧ score t s = z then 1 else 0 := by
  sorry

theorem histogram_response_exact (t : Tree ℕ) (m : ℕ) (g : ℕ → ℝ) :
    histogramMap g (scoreTable t m) / (population t).choose m =
      expectation t m (fun s => g (score t s)) := by
  sorry

theorem hill_two_moment_exact (t : Tree ℕ) (H m r : ℕ) :
    hillTwoMoment t H m r = expectation t m (fun s => hillTwo t H m s ^ r) := by
  sorry

theorem hill_two_variance_exact (t : Tree ℕ) (H m : ℕ) :
    variance t m (hillTwo t H m) =
      hillTwoMoment t H m 2 - (hillTwoMoment t H m 1) ^ 2 := by
  sorry

theorem clock_mass (t : Tree ℕ) (H : ℕ) (hc : Clock t H) (s : Finset (Obs t)) :
    mass t s = H * s.card := by
  sorry

theorem clock_score_bounds (t : Tree ℕ) (H : ℕ) (hc : Clock t H)
    (s : Finset (Obs t)) :
    H * s.card ≤ score t s ∧ score t s ≤ H * s.card ^ 2 := by
  sorry

theorem clock_score_pos (t : Tree ℕ) (H : ℕ) (hc : Clock t H)
    (hH : 0 < H) (s : Finset (Obs t)) (hs : 0 < s.card) : 0 < score t s := by
  sorry

theorem work_bound {A : Type*} (t : Tree A) (m : ℕ) :
    work t m ≤ 3 * nodes t * (m + 1) ^ 2 := by
  sorry

theorem two_tip_distribution :
    scoreTable (.node 0 (.leaf 2 1) (.leaf 1 1)) 2 =
      Polynomial.monomial 4 1 + Polynomial.monomial 2 2 := by
  sorry

theorem two_tip_shannon_values :
    Real.exp (entropyTerm 2 2 + entropyTerm 2 0) = 1 ∧
      Real.exp (entropyTerm 2 1 + entropyTerm 2 1) = 2 := by
  sorry

theorem two_tip_shannon_gap : (2 : ℝ) ^ ((2 : ℝ) / 3) < 5 / 3 := by
  sorry

theorem two_tip_gap :
    ((1 : ℝ) + 2 * 2) / 3 = 5 / 3 ∧
    ((1 : ℝ) + 2 * 2 ^ 2) / 3 - (5 / 3) ^ 2 = 2 / 9 ∧
    (1 : ℝ) / ((1 + 2 * (1 / 2)) / 3) = 3 / 2 ∧
    (3 / 2 : ℝ) < 5 / 3 := by
  sorry

theorem score_le_total_length (t : Tree ℕ) :
    ∀ s : Finset (Obs t), score t s ≤ totalLength t * s.card ^ 2 := by
  sorry

theorem positive_mass (t : Tree ℕ) : PositivePaths t →
    ∀ s : Finset (Obs t), 0 < s.card → 0 < mass t s := by
  sorry

theorem positive_score (t : Tree ℕ) (hp : PositivePaths t)
    (s : Finset (Obs t)) (hs : 0 < s.card) : 0 < score t s := by
  sorry

theorem packed_energy (B : ℕ) (t : Tree ℕ) :
    ∀ s : Finset (Obs t),
      natEnergy (fun l k => l * (B * k + k ^ 2)) t s = packedScore B t s := by
  sorry

theorem packed_response_exact (B : ℕ) (t : Tree ℕ) (m : ℕ) (g : ℕ → ℝ) :
    histogramMap g (packedTable B t m) / (population t).choose m =
      expectation t m (fun s => g (packedScore B t s)) := by
  sorry

theorem packed_digits (B : ℕ) (t : Tree ℕ) (s : Finset (Obs t))
    (hsmall : score t s < B) :
    packedScore B t s / B = mass t s ∧ packedScore B t s % B = score t s := by
  sorry

theorem score_lt_packed_base (t : Tree ℕ) (m : ℕ)
    (s : Finset (Obs t)) (hs : s.card = m) : score t s < packedBase t m := by
  sorry

theorem hill_two_general_moment_exact (t : Tree ℕ) (m r : ℕ) :
    hillTwoGeneralMoment t m r =
      expectation t m (fun s => hillTwoGeneral t m s ^ r) := by
  sorry

theorem hill_two_general_variance_exact (t : Tree ℕ) (m : ℕ) :
    variance t m (hillTwoGeneral t m) =
      hillTwoGeneralMoment t m 2 - (hillTwoGeneralMoment t m 1) ^ 2 := by
  sorry

theorem nonclock_hill_two_formula (t : Tree ℕ) (m : ℕ) (hm : 0 < m)
    (s : Finset (Obs t)) (hq : 0 < score t s) :
    ((mass t s : ℝ) / m) / ((score t s : ℝ) / (m : ℝ) ^ 2) =
      hillTwoGeneral t m s := by
  sorry

theorem hill_two_general_bounds (t : Tree ℕ) (hp : PositivePaths t)
    (m : ℕ) (hm : 0 < m) (s : Finset (Obs t)) (hs : s.card = m) :
    1 ≤ hillTwoGeneral t m s ∧ hillTwoGeneral t m s ≤ m := by
  sorry

theorem general_eq_clock (t : Tree ℕ) (H m : ℕ) (hc : Clock t H)
    (s : Finset (Obs t)) (hs : s.card = m) :
    hillTwoGeneral t m s = hillTwo t H m s := by
  sorry

theorem mass_le_total_length (t : Tree ℕ) :
    ∀ s : Finset (Obs t), mass t s ≤ totalLength t * s.card := by
  sorry

theorem weight_mass_monomial (f : ℕ → ℕ → ℝ) (t : Tree ℕ)
    (s : Finset (Obs t)) :
    weight (fun l k => Polynomial.monomial (l * k) (f l k)) t s =
      Polynomial.monomial (mass t s) (weight f t s) := by
  sorry

theorem mass_marked_coefficient (f : ℕ → ℕ → ℝ) (t : Tree ℕ) (m a : ℕ) :
    (massMarkedTable f t m).coeff a =
      ∑ s : Finset (Obs t), if s.card = m ∧ mass t s = a then weight f t s else 0 := by
  sorry

theorem conditioned_weight_exact (f : ℕ → ℕ → ℕ → ℝ) (t : Tree ℕ) (m : ℕ) :
    (∑ a ∈ Finset.range (totalLength t * m + 1),
      (massMarkedTable (f a) t m).coeff a) / (population t).choose m =
      expectation t m (fun s => weight (f (mass t s)) t s) := by
  sorry

theorem hill_one_general_moment_exact (t : Tree ℕ) (m : ℕ) (r : ℝ) :
    hillOneGeneralMoment t m r =
      expectation t m (fun s => (hillOneGeneral t m s) ^ r) := by
  sorry

theorem hill_one_general_variance_exact (t : Tree ℕ) (m : ℕ) :
    variance t m (hillOneGeneral t m) =
      hillOneGeneralMoment t m 2 - (hillOneGeneralMoment t m 1) ^ 2 := by
  sorry

end HillRarefactionChallenge
