import EndErosion.Defs

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Classical

namespace EndErosionChallenge

open EndErosion

/-- Theorem 1. A finite batch of independently sampled anchors uses distinct labels. -/
theorem anchors_injective_ae (n : ℕ) :
    ∀ᵐ (u : Fin n → ℝ) ∂(anchorMeasure n), Function.Injective u := by
  sorry

/-- Theorem 1. Finite generators yield normalized semigroups for retained symbols. -/
theorem transition_semigroup {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (hQ : IsGenerator Q) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∀ i, Stochastic (transition Q s i)) ∧
    transition Q (s + t) = transition Q s * transition Q t := by
  sorry

/-- Theorem 1. An erosion step cannot recover an offset removed in its past. -/
theorem erosion_no_return {A : Type} [Fintype A] (b : Template A)
    (t : ℝ) (ht : 0 ≤ t) (I J : Interval b.len)
    (h : transition b.erosion t I J ≠ 0) :
    J.val ⊆ I.val := by
  sorry

/-- Theorem 1. Joint retained intervals and symbols compose across an inserted node. -/
theorem block_kernel_subdivision {A : Type} [Fintype A] [Nonempty A]
    (b : Template A) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∀ x, Stochastic (blockKernel b s x)) ∧
    ∀ x z, blockKernel b (s + t) x z =
      ∑ y, blockKernel b s x y * blockKernel b t y z := by
  sorry

/-- Theorem 2. At the child of a birth edge, the retained residues still have the template prior. -/
theorem birth_symbols_stationary {A : Type} [Fintype A] [Nonempty A]
    (b : Template A) (t : ℝ) (ht : 0 ≤ t) (z : BlockState b.len A) :
    (∑ x, blockStateMass b (pointRow b.len) x * blockKernel b t x z) =
      blockStateMass b (transition b.erosion t (fullInterval b.len)) z := by
  sorry

/-- Theorem 1. The occupation row of both consecutive edge pieces equals that of the uncut edge. -/
theorem occupation_subdivision {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (hQ : IsGenerator Q)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    integratedKernel Q (s + t) =
      integratedKernel Q t + integratedKernel Q s * transition Q t := by
  sorry

/-- Theorem 2. A block likelihood factors after fixing each leaf's retained interval. -/
theorem interval_and_site_pruning {A V : Type} [Fintype A] [Nonempty A] [Fintype V]
    {r : ℕ} (T : Tree V r) (b : Template A) (v : V)
    (eta : Interval b.len → ℝ) (Y : Mark A r) :
    oneBlockMass T b v eta Y =
      ∑ J : Fin r → Interval b.len,
        if Fits T v Y J then
          intervalLeafMass T b v eta J * ∏ j, siteLeafMass T b v Y J j
        else 0 := by
  classical
  sorry

/-- Theorem 2. A birth contributes no residue outside its descendant subtree. -/
theorem mark_impossible_outside_subtree {A V : Type} [Fintype A] [Nonempty A]
    [Fintype V] {r : ℕ} (T : Tree V r) (b : Template A) (v : V)
    (eta : Interval b.len → ℝ) (Y : Mark A r)
    (h : ∃ i, ¬ Below T v (T.leaf i) ∧ Y i ≠ []) :
    oneBlockMass T b v eta Y = 0 := by
  sorry

/-- Theorem 2. A leaf of specified nonzero observed length has at most L offset placements. -/
theorem interval_assignment_bound {A V : Type} [Fintype A] {r L : ℕ}
    (T : Tree V r) (b : Template A) (v : V) (Y : Mark A r) (hL : b.len ≤ L) :
    ((Finset.univ : Finset (Fin r → Interval b.len)).filter
      (fun J => Fits T v Y J)).card ≤ L ^ r := by
  classical
  sorry

/-- Equations (2)--(3). A birth's stationary substitution prior allows age integration on intervals. -/
theorem integrated_origin_mass {A V : Type} [Fintype A] [Nonempty A] [Fintype V]
    {r : ℕ} (T : Tree V r) (b : Template A) (v : V) (Y : Mark A r)
    (t : ℝ) (ht : 0 ≤ t) :
    oneBlockMass T b v (integratedKernel b.erosion t (fullInterval b.len)) Y =
      ∫ s in (0 : ℝ)..t,
        oneBlockMass T b v (transition b.erosion s (fullInterval b.len)) Y := by
  sorry

/-- Equations (2)--(3). Total birth intensity partitions into hidden and visible marks. -/
theorem visible_intensity_eq_sum {V B A : Type} [Fintype V] [Fintype B] [Fintype A]
    [Nonempty A] {r L : ℕ} (M : Model A V B r L) :
    visibleIntensity M = ∑ Y ∈ visibleMarks r L, intensity M Y := by
  sorry

/-- Theorem 3. Marginalizing all unobserved interleavings gives the visible-list likelihood. -/
theorem ordered_visible_likelihood {W : Type} (w : W → ℝ) (visible hidden : ℝ)
    (ys : List W) (hv : 0 ≤ visible) (hh : 0 ≤ hidden) :
    thinnedListMass w visible hidden ys = listMass w visible ys := by
  sorry

/-- Theorem 4. Concatenation of a visible mark list is exactly the finite prefix recurrence. -/
theorem prefix_likelihood {A : Type} [Fintype A] {r L : ℕ} (w : Mark A r → ℝ)
    (visible hidden : ℝ) (hv : 0 ≤ visible) (hh : 0 ≤ hidden) (x : Mark A r) :
    rawWordMass L w visible hidden x =
      Real.exp (-visible) *
        ∑ k ∈ Finset.range ((∑ i, (x i).length) + 1),
          prefixTable L w x k (fun i => (x i).length) / (k.factorial : ℝ) := by
  sorry

end EndErosionChallenge
