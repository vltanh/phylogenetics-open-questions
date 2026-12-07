import EndErosion.Main

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Classical

namespace EndErosionChallenge

open EndErosion

/-- Theorem 1. Finite generators yield normalized semigroups for retained symbols. -/
theorem transition_semigroup {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (hQ : IsGenerator Q) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∀ i, Stochastic (transition Q s i)) ∧
    transition Q (s + t) = transition Q s * transition Q t :=
  EndErosion.transition_semigroup Q hQ s t hs ht

/-- Theorem 1. An erosion step cannot recover an offset removed in its past. -/
theorem erosion_no_return {A : Type} [Fintype A] (b : Template A)
    (t : ℝ) (ht : 0 ≤ t) (I J : Interval b.len)
    (h : transition b.erosion t I J ≠ 0) :
    J.val ⊆ I.val :=
  EndErosion.erosion_no_return b t ht I J h

/-- Theorem 1. The occupation row of both consecutive edge pieces equals that of the uncut edge. -/
theorem occupation_subdivision {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (hQ : IsGenerator Q)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    integratedKernel Q (s + t) =
      integratedKernel Q t + integratedKernel Q s * transition Q t :=
  EndErosion.occupation_subdivision Q hQ s t hs ht

/-- Theorem 2. A block likelihood factors after fixing each leaf's retained interval. -/
theorem interval_and_site_pruning {A V : Type} [Fintype A] [Nonempty A] [Fintype V]
    {r : ℕ} (T : Tree V r) (b : Template A) (v : V)
    (eta : Interval b.len → ℝ) (Y : Mark A r) :
    oneBlockMass T b v eta Y =
      ∑ J : Fin r → Interval b.len,
        if Fits T v Y J then
          intervalLeafMass T b v eta J * ∏ j, siteLeafMass T b v Y J j
        else 0 :=
  EndErosion.interval_and_site_pruning T b v eta Y

/-- Theorem 2. A birth contributes no residue outside its descendant subtree. -/
theorem mark_impossible_outside_subtree {A V : Type} [Fintype A] [Nonempty A]
    [Fintype V] {r : ℕ} (T : Tree V r) (b : Template A) (v : V)
    (eta : Interval b.len → ℝ) (Y : Mark A r)
    (h : ∃ i, ¬ Below T v (T.leaf i) ∧ Y i ≠ []) :
    oneBlockMass T b v eta Y = 0 :=
  EndErosion.mark_impossible_outside_subtree T b v eta Y h

/-- Theorem 2. A leaf of specified nonzero observed length has at most L offset placements. -/
theorem interval_assignment_bound {A V : Type} [Fintype A] {r L : ℕ}
    (T : Tree V r) (b : Template A) (v : V) (Y : Mark A r) (hL : b.len ≤ L) :
    ((Finset.univ : Finset (Fin r → Interval b.len)).filter
      (fun J => Fits T v Y J)).card ≤ L ^ r :=
  EndErosion.interval_assignment_bound T b v Y hL

/-- Equations (2)--(3). A birth's stationary substitution prior allows age integration on intervals. -/
theorem integrated_origin_mass {A V : Type} [Fintype A] [Nonempty A] [Fintype V]
    {r : ℕ} (T : Tree V r) (b : Template A) (v : V) (Y : Mark A r)
    (t : ℝ) (ht : 0 ≤ t) :
    oneBlockMass T b v (integratedKernel b.erosion t (fullInterval b.len)) Y =
      ∫ s in (0 : ℝ)..t,
        oneBlockMass T b v (transition b.erosion s (fullInterval b.len)) Y :=
  EndErosion.integrated_origin_mass T b v Y t ht

/-- Theorem 3. Marginalizing all unobserved interleavings gives the visible-list likelihood. -/
theorem ordered_visible_likelihood {W : Type} (w : W → ℝ) (visible hidden : ℝ)
    (ys : List W) (hv : 0 ≤ visible) (hh : 0 ≤ hidden) :
    thinnedListMass w visible hidden ys = listMass w visible ys :=
  EndErosion.ordered_visible_likelihood w visible hidden ys hv hh

end EndErosionChallenge
