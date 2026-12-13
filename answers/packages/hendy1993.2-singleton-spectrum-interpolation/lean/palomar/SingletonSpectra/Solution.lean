import Mathlib

namespace SingletonSpectraChallenge

open scoped BigOperators Topology
noncomputable section

structure GraphData (v e : ℕ) where
  ends : Fin e → Fin v × Fin v

def adjacent {v e : ℕ} (g : GraphData v e) (keep : Finset (Fin e)) (a b : Fin v) : Prop :=
  ∃ i ∈ keep, (g.ends i = (a, b) ∨ g.ends i = (b, a))

def reachable {v e : ℕ} (g : GraphData v e) (keep : Finset (Fin e)) (a b : Fin v) : Prop :=
  Relation.ReflTransGen (adjacent g keep) a b

def consecutive {v e : ℕ} (g : GraphData v e) : List (Fin v) → Prop
  | [] => True
  | a :: rest =>
    match rest.head? with
    | none => True
    | some b => adjacent g Finset.univ a b ∧ consecutive g rest

def isPath {v e : ℕ} (g : GraphData v e) (a b : Fin v) (path : List (Fin v)) : Prop :=
  path.head? = some a ∧ path.getLast? = some b ∧ path.Nodup ∧ consecutive g path

def isTree {v e : ℕ} (g : GraphData v e) : Prop :=
  (∀ j, (g.ends j).1 ≠ (g.ends j).2) ∧
  (∀ i j, (g.ends i = g.ends j ∨ g.ends i = ((g.ends j).2, (g.ends j).1)) → i = j) ∧
  ∀ a b, ∃! path : List (Fin v), isPath g a b path

def componentRoots {v e : ℕ} (g : GraphData v e) (keep : Finset (Fin e)) : Finset (Fin v) := by
  classical
  exact Finset.univ.filter (fun x => ∀ y, reachable g keep x y → x ≤ y)

def markedCount {v e : ℕ} (g : GraphData v e) (keep : Finset (Fin e))
    (marked : Finset (Fin v)) (root : Fin v) : ℕ := by
  classical
  exact (marked.filter (reachable g keep root)).card

def oddComponents {v e : ℕ} (g : GraphData v e) (keep : Finset (Fin e))
    (marked : Finset (Fin v)) : ℕ :=
  ((componentRoots g keep).filter (fun root => markedCount g keep marked root % 2 = 1)).card

def oddCut {v e : ℕ} (g : GraphData v e) (marked : Finset (Fin v)) (j : Fin e) : Prop :=
  markedCount g (Finset.univ.erase j) marked (g.ends j).1 % 2 = 1

def oddEdges {v e : ℕ} (g : GraphData v e) (marked : Finset (Fin v)) : Finset (Fin e) := by
  classical
  exact Finset.univ.filter (oddCut g marked)

def mass {e : ℕ} (retention : Fin e → ℝ) (keep : Finset (Fin e)) : ℝ :=
  ∏ j : Fin e, if j ∈ keep then retention j else 1 - retention j

def forestPolynomial {v e : ℕ} (g : GraphData v e) (retention : Fin e → ℝ)
    (marked : Finset (Fin v)) (z : ℝ) : ℝ :=
  ∑ keep ∈ (Finset.univ : Finset (Fin e)).powerset,
    mass retention keep * z ^ (oddComponents g keep marked / 2)

def signMoment {v e : ℕ} (g : GraphData v e) (retention : Fin e → ℝ)
    (marked : Finset (Fin v)) (frequency : ℝ) : ℝ :=
  ∑ keep ∈ (Finset.univ : Finset (Fin e)).powerset,
    mass retention keep *
      ∏ root ∈ componentRoots g keep,
        if markedCount g keep marked root % 2 = 0 then 1 else 1 - 2 * frequency

def retentionRange {e : ℕ} (q : Fin e → ℝ) : Prop :=
  ∀ j, 0 < q j ∧ q j ≤ 1

theorem singleton_moment_evaluates {v e : ℕ} (g : GraphData v e)
    (q : Fin e → ℝ) (marked : Finset (Fin v)) (even : Even marked.card) (frequency : ℝ) :
    signMoment g q marked frequency =
      forestPolynomial g q marked ((1 - 2 * frequency) ^ 2) := by
  sorry

theorem forest_polynomial_endpoints {v e : ℕ} (g : GraphData v e) (tree : isTree g)
    (q : Fin e → ℝ) (range : retentionRange q) (marked : Finset (Fin v)) (even : Even marked.card) :
    forestPolynomial g q marked 1 = 1 ∧
    forestPolynomial g q marked 0 = ∏ j ∈ oddEdges g marked, q j := by
  sorry

def interpolationWeight {d : ℕ} (nodes : Fin (d + 1) → ℝ) (j : Fin (d + 1)) : ℝ :=
  ∏ k ∈ (Finset.univ.erase j), (-nodes k) / (nodes j - nodes k)

theorem interpolate_zero {v e d : ℕ} (g : GraphData v e) (tree : isTree g)
    (q : Fin e → ℝ) (range : retentionRange q) (marked : Finset (Fin v)) (even : Even marked.card)
    (degreeBound : marked.card / 2 ≤ d) (nodes : Fin (d + 1) → ℝ)
    (distinct : Function.Injective nodes) :
    (∑ j, interpolationWeight nodes j * forestPolynomial g q marked (nodes j)) =
      ∏ j ∈ oddEdges g marked, q j := by
  sorry

theorem plug_in_interpolation {d : ℕ} (nodes values : Fin (d + 1) → ℝ)
    (distinct : Function.Injective nodes)
    (nodeEstimate valueEstimate : ℕ → Fin (d + 1) → ℝ)
    (convergentNodes : ∀ j, Filter.Tendsto (fun n => nodeEstimate n j) Filter.atTop (nhds (nodes j)))
    (convergentValues : ∀ j, Filter.Tendsto (fun n => valueEstimate n j) Filter.atTop (nhds (values j))) :
    Filter.Tendsto
      (fun n => ∑ j, interpolationWeight (nodeEstimate n) j * valueEstimate n j)
      Filter.atTop (nhds (∑ j, interpolationWeight nodes j * values j)) := by
  sorry

def hadamardEdgeEntry {v e : ℕ} (g : GraphData v e)
    (q : Fin e → ℝ) (marked : Finset (Fin v)) : ℝ := by
  classical
  exact ∑ j : Fin e, ((if oddCut g marked j then -1 else 1) - 1) * (-Real.log (q j) / 2)

theorem log_recovers_edge_entry {v e : ℕ} (g : GraphData v e) (tree : isTree g)
    (q : Fin e → ℝ) (range : retentionRange q) (marked : Finset (Fin v)) (even : Even marked.card) :
    Real.log (forestPolynomial g q marked 0) = hadamardEdgeEntry g q marked := by
  sorry

def alpha (p : ℝ) : ℝ := 4 * p * (1 - p)

theorem pool_two_leaves {v e : ℕ} (g : GraphData v e) (tree : isTree g)
    (q : Fin e → ℝ) (range : retentionRange q) (marked : Finset (Fin v)) (pair : marked.card = 2)
    (pi : Fin 4 → ℝ) (positive : ∀ x, 0 < pi x) (unit : (∑ x, pi x) = 1) :
    forestPolynomial g q marked 0 =
      1 - ((∑ x, (1 - signMoment g q marked (pi x))) / 4) / (1 - ∑ x, (pi x) ^ 2) := by
  sorry

def uniformQuartet : GraphData 6 5 where
  ends j := if j.val = 0 then (4, 0)
    else if j.val = 1 then (4, 1)
    else if j.val = 2 then (4, 5)
    else if j.val = 3 then (5, 2)
    else (5, 3)

def fourTaxa : Finset (Fin 6) := {0, 1, 2, 3}

theorem quartet_negative_log_argument :
    isTree uniformQuartet ∧
    signMoment uniformQuartet (fun _ => 1 / 2) fourTaxa (1 / 4) = 55 / 256 ∧
    1 + (signMoment uniformQuartet (fun _ => 1 / 2) fourTaxa (1 / 4) - 1) /
      alpha (1 / 4) = -3 / 64 := by
  sorry

end

end SingletonSpectraChallenge
