import CommonRefinements.Results

open scoped BigOperators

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
  exact CommonRefinements.hybrid_message_bounds hT hR g h D hD hdegree p hp hshort u v u' v' hsplit hEdge hEdge' hu hv s

theorem expected_common_refinement_gap {n n' w a : ℕ} {T : Phylo n a} {R : Phylo n' a}
    {C : Phylo w a} (hT : binary T) (hR : binary R) (g : Refines T C) (h : Refines R C)
    (D : ℕ) (hD : 3 ≤ D) (hdegree : boundedDegree C D) (p : ℝ)
    (hp : 0 < p) (hshort : p ≤ 1 / (240 * (D : ℝ)^4)) :
    (changedBlocks g h : ℝ) * p / 2 ≤ expectedGap T R p := by
  exact CommonRefinements.expected_common_refinement_gap hT hR g h D hD hdegree p hp hshort

theorem common_refinement_tail {n n' w a : ℕ} {T : Phylo n a} {R : Phylo n' a}
    {C : Phylo w a} (hT : binary T) (hR : binary R) (g : Refines T C) (h : Refines R C)
    (D : ℕ) (hD : 3 ≤ D) (hdegree : boundedDegree C D) (p : ℝ)
    (hp : 0 < p) (hshort : p ≤ 1 / (240 * (D : ℝ)^4))
    (hdifferent : 0 < changedBlocks g h) (sites : ℕ) :
    tieOrWinMass T R p sites ≤ Real.exp (-((sites : ℝ) * p / (32 * (D : ℝ)^3))) := by
  exact CommonRefinements.common_refinement_tail hT hR g h D hD hdegree p hp hshort hdifferent sites

theorem degree_five_unbounded_tbr (m : ℕ) (hm : 0 < m) :
    ∃ (n w a : ℕ) (T R : Phylo n a) (C : Phylo w a),
      binary T ∧ binary R ∧ boundedDegree C 5 ∧
      ∃ (g : Refines T C) (h : Refines R C),
        changedBlocks g h = m ∧
        (∃ x, parsimony T x = m ∧ parsimony R x = 2 * m) ∧
        ∀ k < m, ¬tbrLength T R k := by
  exact CommonRefinements.degree_five_unbounded_tbr m hm

end CommonRefinementsChallenge
