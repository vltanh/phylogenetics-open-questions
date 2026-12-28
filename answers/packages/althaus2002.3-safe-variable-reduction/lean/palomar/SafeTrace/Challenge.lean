module

public import SafeTrace.Defs

@[expose] public section

set_option autoImplicit false

namespace SafeTrace

open scoped BigOperators

theorem canonicalWalk (start finish : Index) (h1 : start.1 ≤ finish.1)
    (h2 : start.2 ≤ finish.2) (labels : List Label) :
    pathBetween start finish labels ↔
      ∃! pairs : Matches, inRectangle start finish pairs ∧
        labels = traceLabels finish start pairs := by
  sorry

theorem forcedDecomposition (start finish : Index) (forced : Label) (labels : List Label) :
    pathBetween start finish labels ∧ forced ∈ labels ↔
      ∃ pre post : List Label, ∃ u v : Node, ∃ finalMode,
        labels = pre ++ [forced] ++ post ∧
        labeledWalk ⟨start.1, start.2, .fresh⟩ pre = some u ∧
        normalizedStep u forced = some v ∧
        labeledWalk v post = some ⟨finish.1, finish.2, finalMode⟩ := by
  sorry

theorem cutPremium (cost : Label → ℝ) (finish cut : Index) (pairs : Matches)
    (hm : inRectangle (0, 0) finish pairs)
    (hc : cut.1 ≤ finish.1 ∧ cut.2 ≤ finish.2)
    (hAligned : ∀ p ∈ pairs,
      (p.1 ≤ cut.1 ∧ p.2 ≤ cut.2) ∨ (cut.1 < p.1 ∧ cut.2 < p.2)) :
    traceScore cost (0, 0) finish pairs ≤
      traceScore cost (0, 0) cut (leftFragment cut pairs) +
      traceScore cost cut finish (rightFragment cut pairs) +
      premium (leftCost cost) finish.1 cut.1 + premium (rightCost cost) finish.2 cut.2 := by
  sorry

theorem projectedCutCap (cost : Label → ℝ) (finish cut : Index) (pairs : Matches)
    (hm : inRectangle (0, 0) finish pairs)
    (hc : cut.1 ≤ finish.1 ∧ cut.2 ≤ finish.2)
    (hAligned : ∀ p ∈ pairs,
      (p.1 ≤ cut.1 ∧ p.2 ≤ cut.2) ∨ (cut.1 < p.1 ∧ cut.2 < p.2))
    (opt first last : ℝ)
    (hOpt : traceScore cost (0, 0) finish pairs ≤ opt)
    (hFirst : traceScore cost (0, 0) cut (leftFragment cut pairs) ≤ first)
    (hLast : traceScore cost cut finish (rightFragment cut pairs) ≤ last) :
    traceScore cost (0, 0) finish pairs ≤ cutCap opt first last
      (premium (leftCost cost) finish.1 cut.1) (premium (rightCost cost) finish.2 cut.2) := by
  sorry

theorem sharedCut {H : Type*} [Fintype H] (sizes : H → ℕ)
    (used : (h : H) → Fin (sizes h + 1)) (contribution : H → ℝ)
    (iCap jCap : (h : H) → Fin (sizes h + 1) → ℝ) (upper : H → ℝ)
    (hpair : ∀ h, contribution h ≤ iCap h (used h) + jCap h (used h))
    (hmax : ∀ h (p : Fin (sizes h + 1)), iCap h p + jCap h p ≤ upper h) :
    (∑ h, contribution h) ≤ ∑ h, upper h := by
  sorry

theorem fullDualBound {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]
    (lp : LP V I J) (lam : I → ℝ) (nu : J → ℝ) (hLam : ∀ i, 0 ≤ lam i)
    (x : V → ℝ) (hx : Feasible lp x) :
    objective lp x ≤ boxBound lp lam nu := by
  sorry

theorem forcedDualBound {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]
    (lp : LP V I J) (lam : I → ℝ) (nu : J → ℝ) (hLam : ∀ i, 0 ≤ lam i)
    (x : V → ℝ) (hx : Feasible lp x) (v : V) (hv : x v = 1) :
    objective lp x ≤ boxBound lp lam nu - max 0 (-residual lp lam nu v) := by
  sorry

theorem pricedOptimum {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]
    (lp : LP V I J) (S : Finset V) (lam : I → ℝ) (nu : J → ℝ)
    (hLam : ∀ i, 0 ≤ lam i) (x : V → ℝ) (_hx : Feasible lp x)
    (hprice : ∀ v ∉ S, residual lp lam nu v ≤ 0)
    (hdual : objective lp x = rowRhs lp lam nu + ∑ v ∈ S, max 0 (residual lp lam nu v)) :
    ∀ y, Feasible lp y → objective lp y ≤ objective lp x := by
  sorry

end SafeTrace
