module

public import ComponentApprox.Defs

@[expose] public section

open scoped BigOperators

namespace ComponentApproxChallenge

open ComponentApprox

noncomputable section

/-- Lemma 2, the complement contributes at least one vertex of the cut quotient. -/
theorem cut_controls_components (inside outside cutEdges : ℕ)
    (treeQuotient : inside + outside = cutEdges + 1)
    (nonemptyComplement : 1 ≤ outside) :
    inside ≤ cutEdges := by
  sorry

/-- Lemma 2, deleting walk positions cannot create more cut crossings. -/
theorem shortcut_cut_bound {V : Type*}
    (inClass : V → Bool) (terminalOrder walk : List V)
    (subsequence : terminalOrder.Sublist walk) :
    crossings inClass terminalOrder ≤ crossings inClass walk := by
  sorry

/-- Lemma 2 and equation (1), the profile budget once the per-character
quotient and the doubled traversal have supplied their edge counts. -/
theorem profile_budget_from_promise {V : Type*}
    (inClass : V → Bool) (terminalOrder walk : List V)
    (h states components : ℕ)
    (subsequence : terminalOrder.Sublist walk)
    (quotientVertices : components ≤ h * states)
    (walkCrossings : crossings inClass walk ≤ 2 * (components - 1)) :
    crossings inClass terminalOrder ≤ 2 * (h * states - 1) := by
  sorry

/-- Lemma 3, the two-coordinate factor is concave along the swap line. -/
theorem factor_swap_concave (a x y p q u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (weights : u + v = 1) :
    u * swapFactor a x y p + v * swapFactor a x y q ≤
      swapFactor a x y (u * p + v * q) := by
  sorry

/-- Lemma 3 and equation (3), initializing the potential from the cut budgets. -/
theorem initial_potential_bound {State Edge : Type*} [Fintype State]
    (cut : State → Finset Edge) (a B : State → ℝ) (threshold : State → ℕ)
    (x : Edge → ℝ)
    (base : ∀ s, 1 < a s) (nonneg : ∀ e, 0 ≤ x e)
    (budgets : ∀ s, (∑ e ∈ cut s, x e) ≤ B s) :
    potential cut a threshold x ≤
      ∑ s, Real.exp ((a s - 1) * B s) / (a s) ^ threshold s := by
  sorry

/-- Lemma 3, each integral cut lies strictly below its threshold when the
total potential is strictly below one. -/
theorem potential_certifies_cut {State Edge : Type*}
    [Fintype State] [DecidableEq Edge]
    (cut : State → Finset Edge) (a : State → ℝ) (threshold : State → ℕ)
    (chosen : Finset Edge) (base : ∀ s, 1 < a s)
    (cutPotential : potential cut a threshold (fun e => if e ∈ chosen then 1 else 0) < 1) :
    ∀ s, ((cut s) ∩ chosen).card < threshold s := by
  sorry

/-- Theorem 1, the large-arity branch's potential threshold.
Here rMinusOne is the maximum number of observed states minus one. -/
theorem arity_only_threshold (m rMinusOne a ε : ℝ) (t : ℕ)
    (hm : 0 < m) (hr : 0 ≤ rMinusOne) (ha : 1 < a) (hε : 0 < ε)
    (base : 2 * (a - 1) ≤ (2 + ε / 2) * Real.log a)
    (regime : Real.log m ≤ (ε / 2) * rMinusOne * Real.log a)
    (threshold : (2 + ε) * rMinusOne < (t : ℝ)) :
    m * Real.exp (2 * (a - 1) * rMinusOne) / a ^ t < 1 := by
  sorry

end
end ComponentApproxChallenge
