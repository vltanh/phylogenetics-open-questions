import Mathlib

/-! Canonical definitions. This block is copied verbatim into the independent Challenge. -/
namespace CladeHistories

open scoped BigOperators

inductive Tree where
  | leaf : ℕ → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

instance : Inhabited Tree := ⟨Tree.leaf 0⟩

def Tree.labels : Tree → Finset ℕ
  | .leaf a => {a}
  | .fork a b => a.labels ∪ b.labels

def Tree.clades : Tree → Finset (Finset ℕ)
  | .leaf _ => ∅
  | .fork a b => insert (a.labels ∪ b.labels) (a.clades ∪ b.clades)

abbrev Forest := List Tree

/-- Each unordered pair of positions is used once; multiplicities retain ranked histories. -/
def oneMerge (f : Forest) : List Forest :=
  (List.range f.length).flatMap fun i =>
    ((List.range f.length).filter fun j => decide (i < j)).map fun j =>
      ((List.range f.length).filter fun h => decide (h ≠ i ∧ h ≠ j)).map (fun h => f.getD h (.leaf 0)) ++
        [.fork (f.getD i (.leaf 0)) (f.getD j (.leaf 0))]

def mergeSteps : ℕ → Forest → List Forest
  | 0, f => [f]
  | r + 1, f => (oneMerge f).flatMap (mergeSteps r)

inductive Population where
  | tip : ℕ → Population
  | edge : Population → Population → ℕ → Population
  | root : Population → Population → Population
  deriving DecidableEq, Repr

def histories : Population → List Forest
  | .tip a => [[.leaf a]]
  | .edge a b r => (histories a).flatMap fun fa =>
      (histories b).flatMap fun fb => mergeSteps r (fa ++ fb)
  | .root a b => (histories a).flatMap fun fa =>
      (histories b).flatMap fun fb => mergeSteps ((fa ++ fb).length - 1) (fa ++ fb)

inductive Shape where
  | balanced4 | caterpillar4 | balanced5 | pseudocaterpillar5 | caterpillar5
  deriving DecidableEq, Repr, Fintype

abbrev Counts := Fin 4 × Fin 4 × Fin 4

def examplePopulation (s : Shape) (h : Counts) : Population :=
  let a := Population.tip 0
  let b := Population.tip 1
  let c := Population.tip 2
  let d := Population.tip 3
  let e := Population.tip 4
  let x := h.1.val
  let y := h.2.1.val
  let z := h.2.2.val
  match s with
  | .balanced4 => .root (.edge a b x) (.edge c d y)
  | .caterpillar4 => .root (.edge (.edge a b x) c y) d
  | .balanced5 => .root (.edge (.edge a b x) c y) (.edge d e z)
  | .pseudocaterpillar5 => .root (.edge (.edge a b x) (.edge d e y) z) c
  | .caterpillar5 => .root (.edge (.edge (.edge a b x) c y) d z) e

/-- A, B, C, D, E are encoded by 0, 1, 2, 3, 4. -/
def extraTerms (s : Shape) (second : Bool) : List (ℤ × Finset ℕ) :=
  match s with
  | .balanced4 => [(1,{0,1}),(-1,{2,3}),(-2,{0,1,2}),(2,{0,2,3})]
  | .caterpillar4 => [(1,{0,1}),(2,{0,2}),(9,{2,3}),(-1,{0,1,2}),
      (-11,{0,1,3}),(-4,{0,2,3})]
  | .balanced5 => if second then
      [(11,{0,1}),(22,{0,2}),(-25,{3,4}),(14,{0,1,2}),(-22,{0,1,3}),
       (-44,{0,2,3}),(24,{2,3,4}),(-50,{0,1,2,3}),(4,{0,1,3,4}),(56,{0,2,3,4})]
    else
      [(22,{2,3}),(5,{3,4}),(-5,{0,1,2}),(-22,{0,1,3}),(15,{2,3,4}),
       (10,{0,1,2,3}),(-25,{0,1,3,4}),(-20,{0,2,3,4})]
  | .pseudocaterpillar5 => [(1,{0,1}),(-1,{3,4}),(-6,{0,1,2}),(-2,{0,1,3}),
      (2,{0,3,4}),(6,{2,3,4})]
  | .caterpillar5 => [(5,{0,1}),(10,{0,2}),(24,{2,3}),(62,{3,4}),(2,{0,1,2}),
      (-20,{0,1,3}),(-29,{0,1,4}),(8,{0,2,3}),(-58,{0,2,4}),(45,{2,3,4}),
      (-7,{0,1,2,3}),(-76,{0,1,2,4}),(-44,{0,1,3,4}),(2,{0,2,3,4})]

def treeScore (terms : List (ℤ × Finset ℕ)) (t : Tree) : ℤ :=
  (terms.map fun q => if q.2 ∈ t.clades then q.1 else 0).sum

def historyScoreSum (s : Shape) (second : Bool) (h : Counts) : ℤ :=
  ((histories (examplePopulation s h)).map fun f =>
    treeScore (extraTerms s second) (f.getD 0 (.leaf 0))).sum

def historyMean (s : Shape) (second : Bool) (h : Counts) : ℚ :=
  (historyScoreSum s second h : ℚ) / (histories (examplePopulation s h)).length

def cladeFrequency (s : Shape) (h : Counts) (C : Finset ℕ) : ℚ :=
  (((histories (examplePopulation s h)).filter fun f =>
      decide (C ∈ (f.getD 0 (.leaf 0)).clades)).length : ℚ) /
      (histories (examplePopulation s h)).length

/-- First-step recursion for a specified pair, with b outside lineages. -/
def pairRoot : ℕ → ℚ
  | 0 => 1
  | b + 1 => (1 + ((b + 1).choose 2 : ℚ) * pairRoot b) / ((b + 3).choose 2 : ℚ)

/-- First-step recursion for a specified triple, with b outside lineages. -/
def tripleRoot : ℕ → ℚ
  | 0 => 1
  | b + 1 => (3 * pairRoot (b + 1) + ((b + 1).choose 2 : ℚ) * tripleRoot b) /
      ((b + 4).choose 2 : ℚ)

/-- Three contrasts: p(A)-p(B), p(abd)-p(ade), p(abc)-p(dec). -/
def noStemContrasts (m : ℕ) : Fin 3 → ℚ :=
  ![1 - pairRoot (m + 1), pairRoot (m + 1), pairRoot (m + 1) - tripleRoot m]

def mergedStemContrasts : Fin 3 → ℚ := ![2/3, 1/3, 0]

/-- Delta is the difference of the two asymmetric cherry-entry masses;
    theta is the probability that three stem lineages do not merge. -/
def fanContrasts (m : ℕ) (delta theta : ℚ) (i : Fin 3) : ℚ :=
  delta * (theta * noStemContrasts m i + (1 - theta) * mergedStemContrasts i)

/-- Primitive clade channels A, B, ABD, ADE, ABC, CDE for A alone collapsed.
    Rows are no merger; one merger VW, UV, UW; or two mergers with that first pair. -/
def stemCladeTable (m : ℕ) (state : Fin 7) : Fin 6 → ℚ :=
  match state.val with
  | 0 => ![1, pairRoot (m + 1), pairRoot (m + 1), 0, pairRoot (m + 1), tripleRoot m]
  | 1 => ![1, 1, 0, 0, pairRoot m, pairRoot m]
  | 2 => ![1, 0, 1, 0, 0, 0]
  | 3 => ![1, 0, 0, 0, 0, 0]
  | 4 => ![1, 1, 0, 0, 0, 0]
  | 5 => ![1, 0, 1, 0, 0, 0]
  | _ => ![1, 0, 0, 0, 0, 0]

def stemCladeMean (m : ℕ) (theta alpha beta : ℚ) (i : Fin 6) : ℚ :=
  theta * stemCladeTable m 0 i +
    alpha * (stemCladeTable m 1 i + stemCladeTable m 2 i + stemCladeTable m 3 i) +
    beta * (stemCladeTable m 4 i + stemCladeTable m 5 i + stemCladeTable m 6 i)

def cladeContrasts (p : Fin 6 → ℚ) : Fin 3 → ℚ := ![p 0 - p 1, p 2 - p 3, p 4 - p 5]

def swapChannels : Fin 6 → Fin 6 := ![1,0,3,2,5,4]

/-- The background is the aggregate contribution of both/neither cherries collapsed. -/
def entranceClades (u v : ℚ) (background h : Fin 6 → ℚ) (i : Fin 6) : ℚ :=
  background i + u * h i + v * h (swapChannels i)

/-- Triangular Kingman rates: rate i = choose(i+1,2). -/
def rate : ℕ → ℕ
  | 0 => 0
  | i + 1 => rate i + i + 1

def countCoefficient (k j i : ℕ) : ℚ :=
  (∏ r ∈ Finset.Ioc j k, (rate r : ℚ)) /
    (∏ r ∈ (Finset.Icc j k).erase i, ((rate r : ℚ) - (rate i : ℚ)))

/-- Standard pure-death count polynomial, from k+1 to j+1 lineages. -/
noncomputable def countPolynomial (k j : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.Icc j k, Polynomial.monomial (rate i) (countCoefficient k j i)

/-- An adaptive postorder count protocol. A leaf is a conditional score;
    a node with k+1 entering lineages chooses j+1 outgoing lineages. -/
inductive Protocol where
  | leaf : ℚ → Protocol
  | branch : (k : ℕ) → (Fin (k + 1) → Protocol) → Protocol

noncomputable def Protocol.value : Protocol → (ℕ → ℚ) → ℚ
  | .leaf a, _ => a
  | .branch k f, x => ∑ j : Fin (k + 1),
      (countPolynomial k j.val).eval (x 0) * (f j).value (fun i => x (i + 1))

def Protocol.leavesZero : Protocol → Prop
  | .leaf a => a = 0
  | .branch _ f => ∀ j, (f j).leavesZero

end CladeHistories

namespace CladeHistoriesChallenge
open CladeHistories
open scoped BigOperators

theorem balanced4_extra : ∀ h : Counts, historyScoreSum .balanced4 false h = 0 := by
  sorry

theorem caterpillar4_extra : ∀ h : Counts, historyScoreSum .caterpillar4 false h = 0 := by
  sorry

theorem balanced5_extra_one : ∀ h : Counts, historyScoreSum .balanced5 false h = 0 := by
  sorry

theorem balanced5_extra_two : ∀ h : Counts, historyScoreSum .balanced5 true h = 0 := by
  sorry

theorem pseudocaterpillar5_extra : ∀ h : Counts, historyScoreSum .pseudocaterpillar5 false h = 0 := by
  sorry

theorem caterpillar5_extra : ∀ h : Counts, historyScoreSum .caterpillar5 false h = 0 := by
  sorry

theorem all_extra_means (s : Shape) (second : Bool) (h : Counts) :
    historyMean s second h = 0 := by
  sorry

theorem arbitrary_history_mixture (s : Shape) (second : Bool) (w : Counts → ℚ) :
    ∑ h : Counts, w h * historyMean s second h = 0 := by
  sorry

theorem score_frequency_bridge : ∀ (s : Shape) (second : Bool) (h : Counts),
    historyMean s second h =
      ((extraTerms s second).map fun q => (q.1 : ℚ) * cladeFrequency s h q.2).sum := by
  sorry

theorem rate_strictMono : StrictMono rate := by
  sorry

theorem rate_choose (n : ℕ) : rate n = (n + 1).choose 2 := by
  sorry

theorem countCoefficient_diagonal_ne_zero (k j : ℕ) (hj : j ≤ k) :
    countCoefficient k j j ≠ 0 := by
  sorry

theorem countPolynomial_coefficient (k j i : ℕ) (hi : i ≤ k) :
    (countPolynomial k j).coeff (rate i) =
      if j ≤ i then countCoefficient k j i else 0 := by
  sorry

theorem count_polynomials_independent (k : ℕ) (a : Fin (k + 1) → ℚ)
    (hz : ∑ j : Fin (k + 1), Polynomial.C (a j) * countPolynomial k j.val = 0) :
    ∀ j, a j = 0 := by
  sorry

theorem count_kernel_separates (k : ℕ) (a : Fin (k + 1) → ℚ)
    (h : ∀ x : ℚ, ∑ j : Fin (k + 1), (countPolynomial k j.val).eval x * a j = 0) :
    ∀ j, a j = 0 := by
  sorry

theorem count_kernel_separates_open (k : ℕ) (a : Fin (k + 1) → ℚ)
    (h : ∀ x : ℚ, 0 < x → x < 1 →
      ∑ j : Fin (k + 1), (countPolynomial k j.val).eval x * a j = 0) :
    ∀ j, a j = 0 := by
  sorry

theorem protocol_zero_iff (p : Protocol) :
    (∀ x : ℕ → ℚ, p.value x = 0) ↔ p.leavesZero := by
  sorry

theorem protocol_open_zero_iff (p : Protocol) :
    (∀ x : ℕ → ℚ, (∀ i, 0 < x i ∧ x i < 1) → p.value x = 0) ↔ p.leavesZero := by
  sorry

theorem pair_root_probability (b : ℕ) :
    pairRoot (b + 1) = 2 / (3 * ((b : ℚ) + 2)) := by
  sorry

theorem triple_root_probability (b : ℕ) :
    tripleRoot (b + 1) = 1 / (((b : ℚ) + 2) * ((b : ℚ) + 3)) := by
  sorry

theorem stem_conditioning_table (m : ℕ) (theta alpha beta : ℚ)
    (hmass : theta + 3 * alpha + 3 * beta = 1) :
    cladeContrasts (stemCladeMean m theta alpha beta) = fanContrasts m 1 theta := by
  sorry

theorem entrance_conditioning_table (u v : ℚ) (background h : Fin 6 → ℚ)
    (hbg : background 0 = background 1 ∧ background 2 = background 3 ∧
      background 4 = background 5) :
    cladeContrasts (entranceClades u v background h) =
      fun i => (u - v) * cladeContrasts h i := by
  sorry

theorem fan_conditioning_bridge (m : ℕ) (theta alpha beta u v : ℚ)
    (background : Fin 6 → ℚ)
    (hmass : theta + 3 * alpha + 3 * beta = 1)
    (hbg : background 0 = background 1 ∧ background 2 = background 3 ∧
      background 4 = background 5) :
    cladeContrasts (entranceClades u v background (stemCladeMean m theta alpha beta)) =
      fanContrasts m (u - v) theta := by
  sorry

theorem fan_closed_form (b : ℕ) (delta theta : ℚ) :
    fanContrasts (b + 1) delta theta =
      ![delta * (2/3 + ((b : ℚ) + 1) * theta / (3 * ((b : ℚ) + 3))),
        delta * (1/3 - ((b : ℚ) + 1) * theta / (3 * ((b : ℚ) + 3))),
        delta * theta * (2 * (b : ℚ) + 1) / (3 * ((b : ℚ) + 2) * ((b : ℚ) + 3))] := by
  sorry

theorem fan_linear_invariant (b : ℕ) (delta theta : ℚ) :
    (2 * (b : ℚ) + 1) *
        (fanContrasts (b + 1) delta theta 0 - 2 * fanContrasts (b + 1) delta theta 1) -
      3 * ((b : ℚ) + 1) * ((b : ℚ) + 2) * fanContrasts (b + 1) delta theta 2 = 0 := by
  sorry

theorem fan_asymmetry_recovery (m : ℕ) (delta theta : ℚ) :
    fanContrasts m delta theta 0 + fanContrasts m delta theta 1 = delta := by
  sorry

theorem fan_survival_recovery (b : ℕ) (delta theta : ℚ) :
    3 * ((b : ℚ) + 2) * ((b : ℚ) + 3) * fanContrasts (b + 1) delta theta 2 =
      (2 * (b : ℚ) + 1) * delta * theta := by
  sorry

theorem fan_identifies_parameters (b : ℕ) (delta theta delta' theta' : ℚ)
    (hdelta : delta ≠ 0)
    (heq : fanContrasts (b + 1) delta theta = fanContrasts (b + 1) delta' theta') :
    delta = delta' ∧ theta = theta' := by
  sorry

theorem fan_all_linear_relations (b : ℕ) (a c d : ℚ) :
    (∀ delta theta : ℚ,
      a * fanContrasts (b + 1) delta theta 0 +
      c * fanContrasts (b + 1) delta theta 1 +
      d * fanContrasts (b + 1) delta theta 2 = 0) ↔
      c = -2 * a ∧ (2 * (b : ℚ) + 1) * d = -3 * ((b : ℚ) + 1) * ((b : ℚ) + 2) * a := by
  sorry

theorem balanced_four_fan (delta theta : ℚ) :
    fanContrasts 0 delta theta 0 - 2 * fanContrasts 0 delta theta 1 = 0 := by
  sorry

end CladeHistoriesChallenge
