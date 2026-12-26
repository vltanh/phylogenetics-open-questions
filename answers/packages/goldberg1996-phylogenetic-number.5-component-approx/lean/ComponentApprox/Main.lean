module

public import ComponentApprox.Defs

@[expose] public section

open scoped BigOperators

namespace ComponentApprox

noncomputable section

/-- Lemma 2, the complement contributes at least one vertex of the cut quotient. -/
theorem cut_controls_components (inside outside cutEdges : ℕ)
    (treeQuotient : inside + outside = cutEdges + 1)
    (nonemptyComplement : 1 ≤ outside) :
    inside ≤ cutEdges := by
  omega

private def crossingStep {V : Type*} (inClass : V → Bool) (u v : V) : ℕ :=
  if inClass u = inClass v then 0 else 1

private theorem crossings_cons_cons {V : Type*} (inClass : V → Bool)
    (u v : V) (rest : List V) :
    crossings inClass (u :: v :: rest) =
      crossingStep inClass u v + crossings inClass (v :: rest) := by
  simp [crossings, crossingStep]

private theorem crossing_triangle {V : Type*} (c : V → Bool) (u v w : V) :
    crossingStep c u w ≤ crossingStep c u v + crossingStep c v w := by
  cases hu : c u <;> cases hv : c v <;> cases hw : c w <;>
    simp [crossingStep, hu, hv, hw]

private theorem crossings_prepend {V : Type*} (c : V → Bool) (u : V) (xs : List V) :
    crossings c xs ≤ crossings c (u :: xs) := by
  cases xs with
  | nil => simp [crossings]
  | cons v tail => rw [crossings_cons_cons]; omega

private theorem crossings_remove_next {V : Type*} (c : V → Bool) (u v : V) (xs : List V) :
    crossings c (u :: xs) ≤ crossings c (u :: v :: xs) := by
  cases xs with
  | nil => simp [crossings]
  | cons w tail =>
      rw [crossings_cons_cons c u w, crossings_cons_cons c u v, crossings_cons_cons c v w]
      have h := crossing_triangle c u v w
      omega

private theorem crossings_sublist_prepend {V : Type*} (c : V → Bool)
    {xs ys : List V} (hs : xs.Sublist ys) (u : V) :
    crossings c (u :: xs) ≤ crossings c (u :: ys) := by
  induction hs generalizing u with
  | slnil => rfl
  | @cons xs ys v h ih => exact (ih u).trans (crossings_remove_next c u v ys)
  | @cons_cons xs ys v h ih =>
      rw [crossings_cons_cons c u v, crossings_cons_cons c u v]
      exact add_le_add_right (ih v) _

/-- Lemma 2, deleting walk positions cannot create more cut crossings. -/
theorem shortcut_cut_bound {V : Type*}
    (inClass : V → Bool) (terminalOrder walk : List V)
    (subsequence : terminalOrder.Sublist walk) :
    crossings inClass terminalOrder ≤ crossings inClass walk := by
  cases walk with
  | nil => rw [List.eq_nil_of_sublist_nil subsequence]
  | cons u tail =>
      refine (crossings_prepend inClass u terminalOrder).trans ?_
      have h := crossings_sublist_prepend inClass subsequence u
      simpa [crossings_cons_cons, crossingStep] using h

/-- Lemma 2 and equation (1), the profile budget once the per-character
quotient and the doubled traversal have supplied their edge counts. -/
theorem profile_budget_from_promise {V : Type*}
    (inClass : V → Bool) (terminalOrder walk : List V)
    (h states components : ℕ)
    (subsequence : terminalOrder.Sublist walk)
    (quotientVertices : components ≤ h * states)
    (walkCrossings : crossings inClass walk ≤ 2 * (components - 1)) :
    crossings inClass terminalOrder ≤ 2 * (h * states - 1) := by
  have hcut := shortcut_cut_bound inClass terminalOrder walk subsequence
  omega

/-- Lemma 3, the two-coordinate factor is concave along the swap line. -/
theorem factor_swap_concave (a x y p q u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (weights : u + v = 1) :
    u * swapFactor a x y p + v * swapFactor a x y q ≤
      swapFactor a x y (u * p + v * q) := by
  have heq : v = 1 - u := by linarith
  have hgap : swapFactor a x y (u * p + v * q) -
      (u * swapFactor a x y p + v * swapFactor a x y q) =
      (a - 1)^2 * u * v * (p - q)^2 := by
    simp only [heq, swapFactor]
    ring
  exact sub_nonneg.mp (hgap ▸ (show 0 ≤ (a - 1)^2 * u * v * (p - q)^2 by positivity))

/-- Lemma 3 and equation (3), initializing the potential from the cut budgets. -/
theorem initial_potential_bound {State Edge : Type*} [Fintype State]
    (cut : State → Finset Edge) (a B : State → ℝ) (threshold : State → ℕ)
    (x : Edge → ℝ)
    (base : ∀ s, 1 < a s) (nonneg : ∀ e, 0 ≤ x e)
    (budgets : ∀ s, (∑ e ∈ cut s, x e) ≤ B s) :
    potential cut a threshold x ≤
      ∑ s, Real.exp ((a s - 1) * B s) / (a s) ^ threshold s := by
  unfold potential
  apply Finset.sum_le_sum
  intro s _
  apply div_le_div_of_nonneg_right _ (pow_nonneg (by linarith [base s]) _)
  have ha : 0 ≤ a s - 1 := by linarith [base s]
  calc
    _ ≤ ∏ e ∈ cut s, Real.exp ((a s - 1) * x e) := by
      apply Finset.prod_le_prod₀
      · intro e _
        have := mul_nonneg ha (nonneg e)
        linarith
      · intro e _
        simpa [add_comm] using Real.add_one_le_exp ((a s - 1) * x e)
    _ = Real.exp ((a s - 1) * ∑ e ∈ cut s, x e) := by
      rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (budgets s) ha)

/-- Lemma 3, each integral cut lies strictly below its threshold when the
total potential is strictly below one. -/
theorem potential_certifies_cut {State Edge : Type*}
    [Fintype State] [DecidableEq Edge]
    (cut : State → Finset Edge) (a : State → ℝ) (threshold : State → ℕ)
    (chosen : Finset Edge) (base : ∀ s, 1 < a s)
    (cutPotential : potential cut a threshold (fun e => if e ∈ chosen then 1 else 0) < 1) :
    ∀ s, ((cut s) ∩ chosen).card < threshold s := by
  classical
  have hprod (s : State) :
      (∏ e ∈ cut s, (1 + (a s - 1) * (if e ∈ chosen then 1 else 0))) =
        (a s) ^ ((cut s) ∩ chosen).card := by
    have hset : (cut s).filter (fun e => e ∈ chosen) = cut s ∩ chosen := by ext e; simp
    rw [← hset, ← Finset.prod_const, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : e ∈ chosen <;> simp [he]
  unfold potential at cutPotential
  have hsum : (∑ s, (a s) ^ ((cut s) ∩ chosen).card / (a s)^threshold s) < 1 := by
    simpa only [hprod] using cutPotential
  intro s
  by_contra! h
  have ha : 0 < a s := zero_lt_one.trans (base s)
  have ht : (1 : ℝ) ≤ (a s) ^ ((cut s) ∩ chosen).card / (a s)^threshold s := by
    rw [le_div_iff₀ (pow_pos ha _), one_mul]
    exact pow_le_pow_right₀ (base s).le h
  have he := Finset.single_le_sum
    (s := (Finset.univ : Finset State))
    (f := fun z => (a z) ^ ((cut z) ∩ chosen).card / (a z)^threshold z)
    (fun z _ => div_nonneg (pow_nonneg (zero_lt_one.trans (base z)).le _)
      (pow_nonneg (zero_lt_one.trans (base z)).le _)) (Finset.mem_univ s)
  exact (not_lt_of_ge (ht.trans he)) hsum

/-- Theorem 1, the large-arity branch's potential threshold.
Here rMinusOne is the maximum number of observed states minus one. -/
theorem arity_only_threshold (m rMinusOne a ε : ℝ) (t : ℕ)
    (hm : 0 < m) (hr : 0 ≤ rMinusOne) (ha : 1 < a) (_hε : 0 < ε)
    (base : 2 * (a - 1) ≤ (2 + ε / 2) * Real.log a)
    (regime : Real.log m ≤ (ε / 2) * rMinusOne * Real.log a)
    (threshold : (2 + ε) * rMinusOne < (t : ℝ)) :
    m * Real.exp (2 * (a - 1) * rMinusOne) / a ^ t < 1 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlog : 0 < Real.log a := Real.log_pos ha
  have hb := mul_le_mul_of_nonneg_right base hr
  have hthreshold := mul_lt_mul_of_pos_right threshold hlog
  have hs : Real.log m + 2 * (a - 1) * rMinusOne - (t : ℝ) * Real.log a < 0 := by
    nlinarith
  have hpow : Real.exp ((t : ℝ) * Real.log a) = a ^ t := by
    rw [Real.exp_natCast_mul, Real.exp_log ha0]
  calc
    _ = Real.exp (Real.log m + 2 * (a - 1) * rMinusOne - (t : ℝ) * Real.log a) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log hm, hpow]
    _ < _ := by simpa using Real.exp_lt_exp.mpr hs

end
end ComponentApprox
