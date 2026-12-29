import Mathlib

open scoped BigOperators

namespace CommonRefinements

noncomputable def neighbors {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (G.Adj v)

structure Phylo (n a : ℕ) where
  graph : SimpleGraph (Fin n)
  isTree : graph.IsTree
  label : Fin a ↪ Fin n
  leaves : ∀ v, (∃ x, label x = v) ↔ (neighbors graph v).card = 1
  noDegreeTwo : ∀ v, (neighbors graph v).card ≠ 2

def binary {n a : ℕ} (T : Phylo n a) : Prop :=
  ∀ v, (neighbors T.graph v).card = 1 ∨ (neighbors T.graph v).card = 3

def boundedDegree {n a : ℕ} (C : Phylo n a) (D : ℕ) : Prop :=
  ∀ v, (neighbors C.graph v).card ≤ D

structure Refines {n w a : ℕ} (T : Phylo n a) (C : Phylo w a) where
  block : Fin n → Fin w
  onto : Function.Surjective block
  respectsLabels : ∀ x, block (T.label x) = C.label x
  connectedFibers : ∀ v u, block v = block u →
    Relation.ReflTransGen (fun r s => T.graph.Adj r s ∧ block r = block s) v u
  quotientAdj : ∀ x y, C.graph.Adj x y ↔ x ≠ y ∧
    ∃ e : Fin n × Fin n, T.graph.Adj e.1 e.2 ∧ block e.1 = x ∧ block e.2 = y
  uniqueCrossing : ∀ x y, x ≠ y →
    ∀ e f : Fin n × Fin n, T.graph.Adj e.1 e.2 → T.graph.Adj f.1 f.2 →
      block e.1 = x → block e.2 = y → block f.1 = x → block f.2 = y → e = f

def sameBlock {n n' w a : ℕ} {T : Phylo n a} {R : Phylo n' a} {C : Phylo w a}
    (g : Refines T C) (h : Refines R C) (x : Fin w) : Prop :=
  ∃ bijection : {r : Fin n // g.block r = x} ≃ {s : Fin n' // h.block s = x},
    (∀ u v, T.graph.Adj u.val v.val ↔ R.graph.Adj (bijection u).val (bijection v).val) ∧
    (∀ u y, y ≠ x →
      (∃ v, T.graph.Adj u.val v ∧ g.block v = y) ↔
      (∃ v, R.graph.Adj (bijection u).val v ∧ h.block v = y))

noncomputable def changedBlocks {n n' w a : ℕ} {T : Phylo n a} {R : Phylo n' a} {C : Phylo w a}
    (g : Refines T C) (h : Refines R C) : ℕ := by
  classical
  exact (Finset.univ.filter fun x => ¬sameBlock g h x).card

noncomputable def edges {n a : ℕ} (T : Phylo n a) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e => e.1 < e.2 ∧ T.graph.Adj e.1 e.2

def changes {n : ℕ} (E : Finset (Fin n × Fin n)) (states : Fin n → Bool) : ℕ :=
  (E.filter fun e => states e.1 ≠ states e.2).card

noncomputable def parsimony {n a : ℕ} (T : Phylo n a) (x : Fin a → Bool) : ℕ :=
  sInf {k | ∃ states : Fin n → Bool, (∀ i, states (T.label i) = x i) ∧
    changes (edges T) states = k}

noncomputable def cfn {n a : ℕ} (T : Phylo n a) (p : ℝ) (states : Fin n → Bool) : ℝ :=
  (∏ e ∈ edges T, if states e.1 = states e.2 then 1 - p else p) / 2

def observed {n a : ℕ} (T : Phylo n a) (states : Fin n → Bool) : Fin a → Bool :=
  fun i => states (T.label i)

noncomputable def gap {n n' a : ℕ} (T : Phylo n a) (R : Phylo n' a) (x : Fin a → Bool) : ℝ :=
  (parsimony R x : ℝ) - (parsimony T x : ℝ)

noncomputable def expectedGap {n n' a : ℕ} (T : Phylo n a) (R : Phylo n' a) (p : ℝ) : ℝ :=
  ∑ states : Fin n → Bool, cfn T p states * gap T R (observed T states)

noncomputable def tieOrWinMass {n n' a : ℕ} (T : Phylo n a) (R : Phylo n' a)
    (p : ℝ) (sites : ℕ) : ℝ := by
  classical
  exact ∑ data : Fin sites → Fin n → Bool,
    if (∑ j, gap T R (observed T (data j))) ≤ 0 then ∏ j, cfn T p (data j) else 0

def sameSide {n a : ℕ} (T : Phylo n a) (u v t : Fin n) : Prop :=
  Relation.ReflTransGen (fun b c => T.graph.Adj b c ∧
    ¬((b = u ∧ c = v) ∨ (b = v ∧ c = u))) v t

noncomputable def fringeCosts {n a : ℕ} (T : Phylo n a) (u v : Fin n)
    (x : Fin a → Bool) (permit : Set Bool) : ℕ := by
  classical
  exact sInf {k | ∃ states : Fin n → Bool, states v ∈ permit ∧
    (∀ i, sameSide T u v (T.label i) → states (T.label i) = x i) ∧
    changes ((edges T).filter fun e => sameSide T u v e.1 ∧ sameSide T u v e.2) states = k}

def fitchSet {n a : ℕ} (T : Phylo n a) (u v : Fin n) (x : Fin a → Bool) : Set Bool :=
  {s | fringeCosts T u v x {s} = fringeCosts T u v x Set.univ}

noncomputable def conditionalMass {n a : ℕ} (T : Phylo n a) (p : ℝ)
    (v : Fin n) (s : Bool) (event : (Fin n → Bool) → Prop) : ℝ := by
  classical
  exact (∑ states : Fin n → Bool, if states v = s ∧ event states then cfn T p states else 0) /
    (∑ states : Fin n → Bool, if states v = s then cfn T p states else 0)

noncomputable def splits {n a : ℕ} (T : Phylo n a) : Finset (Finset (Fin a)) := by
  classical
  exact Finset.univ.filter fun S => ∃ u v, T.graph.Adj u v ∧
    ∀ i, i ∈ S ↔ sameSide T u v (T.label i)

noncomputable def restrictedSplits {n a : ℕ} (T : Phylo n a)
    (S : Finset (Fin a)) : Finset (Finset (Fin a)) :=
  ((splits T).image fun U => U ∩ S).filter fun U => U.Nonempty ∧ U ≠ S

def tbrAdjacent {n a : ℕ} (T R : Phylo n a) : Prop :=
  binary T ∧ binary R ∧ ∃ S ∈ splits T, S ∈ splits R ∧
    restrictedSplits T S = restrictedSplits R S ∧
    restrictedSplits T Sᶜ = restrictedSplits R Sᶜ

def tbrLength {n a : ℕ} (T R : Phylo n a) (k : ℕ) : Prop :=
  ∃ seq : Fin (k+1) → Phylo n a, seq 0 = T ∧ seq (Fin.last k) = R ∧
    ∀ j : Fin k, tbrAdjacent (seq j.castSucc) (seq j.succ)

end CommonRefinements

namespace CommonRefinementsChallenge

open CommonRefinements

theorem hybrid_message_bounds {n n' w a : ℕ} {T : Phylo n a} {R : Phylo n' a}
    {C : Phylo w a} (hT : binary T) (hR : binary R) (g : Refines T C) (h : Refines R C)
    (D : ℕ) (hD : 3 ≤ D) (hdegree : boundedDegree C D) (p : ℝ)
    (hp : 0 < p) (hshort : p ≤ 1 / (240 * (D : ℝ)^4))
    (u v : Fin n) (u' v' : Fin n') (hsplit : g.block u ≠ g.block v)
    (hEdge : T.graph.Adj u v) (hEdge' : R.graph.Adj u' v')
    (hu : g.block u = h.block u') (hv : g.block v = h.block v') (s : Bool) :
    conditionalMass T p v s (fun states =>
      fitchSet R u' v' (observed T states) = {Bool.not s}) ≤ 3 * D * p ∧
    conditionalMass T p v s (fun states =>
      fitchSet R u' v' (observed T states) ≠ {s}) ≤ 10 * D * p := by
  sorry

theorem expected_common_refinement_gap {n n' w a : ℕ} {T : Phylo n a} {R : Phylo n' a}
    {C : Phylo w a} (hT : binary T) (hR : binary R) (g : Refines T C) (h : Refines R C)
    (D : ℕ) (hD : 3 ≤ D) (hdegree : boundedDegree C D) (p : ℝ)
    (hp : 0 < p) (hshort : p ≤ 1 / (240 * (D : ℝ)^4)) :
    (changedBlocks g h : ℝ) * p / 2 ≤ expectedGap T R p := by
  sorry

theorem common_refinement_tail {n n' w a : ℕ} {T : Phylo n a} {R : Phylo n' a}
    {C : Phylo w a} (hT : binary T) (hR : binary R) (g : Refines T C) (h : Refines R C)
    (D : ℕ) (hD : 3 ≤ D) (hdegree : boundedDegree C D) (p : ℝ)
    (hp : 0 < p) (hshort : p ≤ 1 / (240 * (D : ℝ)^4))
    (hdifferent : 0 < changedBlocks g h) (sites : ℕ) :
    tieOrWinMass T R p sites ≤ Real.exp (-((sites : ℝ) * p / (32 * (D : ℝ)^3))) := by
  sorry

theorem degree_five_unbounded_tbr (m : ℕ) (hm : 0 < m) :
    ∃ (n w a : ℕ) (T R : Phylo n a) (C : Phylo w a),
      binary T ∧ binary R ∧ boundedDegree C 5 ∧
      ∃ (g : Refines T C) (h : Refines R C),
        changedBlocks g h = m ∧
        (∃ x, parsimony T x = m ∧ parsimony R x = 2 * m) ∧
        ∀ k < m, ¬tbrLength T R k := by
  sorry

end CommonRefinementsChallenge
