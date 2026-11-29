module
public import F81Alignment.Clusters
@[expose] public section
noncomputable section
namespace F81Alignment
variable {τ σ : Type} [Fintype σ] [DecidableEq σ]

def singletonObservation (o : Option σ) : Finset σ := match o with
  | none => ∅
  | some a => {a}

/-- Explicit experiment that independently chooses copy or reset on every edge. -/
def expansion (c : τ → Option σ) : Tree τ → Mix (Requirement σ)
  | .leaf i => .pure ⟨singletonObservation (c i), []⟩
  | .fork l r => (expansion c l).bind (fun u =>
      (expansion c r).bind (fun v => .pure (u.join v)))
  | .edge p t => .choice p (expansion c t)
      ((expansion c t).bind (fun u => .pure u.cut))

theorem expansion_valid (c : τ → Option σ) (t : Tree τ) (ht : t.Valid) :
    (expansion c t).Valid := by
  induction t with
  | leaf i => trivial
  | fork l r il ir =>
      apply Mix.valid_bind (il ht.1)
      apply Mix.all_mono (P := fun _ => True)
      · induction expansion c l with
        | pure x => trivial
        | choice p l r il ir => exact ⟨il, ir⟩
      · intro u _
        apply Mix.valid_bind (ir ht.2)
        induction expansion c r with
        | pure x => trivial
        | choice p l r il ir => exact ⟨il, ir⟩
  | edge p t ih =>
      refine ⟨ht.1, ht.2.1, ih ht.2.2, Mix.valid_bind (ih ht.2.2) ?_⟩
      induction expansion c t with
      | pure x => trivial
      | choice p l r il ir => exact ⟨il, ir⟩

theorem expansion_symbols (c : τ → Option σ) (t : Tree τ) :
    (expansion c t).All (fun u => u.symbols = seen c t) := by
  induction t with
  | leaf i => cases h : c i <;> simp [expansion, Mix.All, Requirement.symbols,
      seen, Tree.leaves, singletonObservation, h]
  | fork l r il ir =>
      apply Mix.all_bind
      apply Mix.all_mono il
      intro u hu
      apply Mix.all_bind
      apply Mix.all_mono ir
      intro v hv
      simpa [Mix.All, Requirement.symbols_join, hu, hv, seen, Tree.leaves] using rfl
  | edge p t ih =>
      refine ⟨ih, Mix.all_bind ?_⟩
      apply Mix.all_mono ih
      intro u hu
      simpa [Mix.All, Requirement.symbols_cut, seen, Tree.leaves] using hu

theorem expansion_conditional (π : Stationary σ) (c : τ → Option σ) (t : Tree τ) (a : σ) :
    (expansion c t).mean (fun u => u.eval π a) = conditional π c t a := by
  induction t generalizing a with
  | leaf i => cases h : c i <;> simp [expansion, Mix.mean, conditional,
      Requirement.eval, Requirement.closedProb, singletonObservation, matches, h, eq_comm]
  | fork l r il ir =>
      simp only [expansion, Mix.mean_bind, Mix.mean, Requirement.eval_join]
      simp only [Mix.mean_mul_left, Mix.mean_mul_right, il, ir, conditional]
  | edge p t ih =>
      simp only [expansion, Mix.mean, Mix.mean_bind, Requirement.eval_cut]
      rw [show (expansion c t).mean (fun u => u.marginal π) = siteLikelihood π c t from by
        simp_rw [Requirement.marginal_eq]
        rw [Mix.mean_sum]
        simp only [Mix.mean_mul_left, ih, siteLikelihood]]
      simp only [ih, conditional, siteLikelihood]

theorem expansion_marginal (π : Stationary σ) (c : τ → Option σ) (t : Tree τ) :
    (expansion c t).mean (fun u => u.marginal π) = siteLikelihood π c t := by
  simp_rw [Requirement.marginal_eq]
  rw [Mix.mean_sum]
  simp only [Mix.mean_mul_left, expansion_conditional, siteLikelihood]

/-- The bound holds for arbitrary topology, unequal frequencies, and edge probabilities. -/
theorem site_split_bound (π : Stationary σ) (c : τ → Option σ) (t : Tree τ)
    (ht : t.Valid) : siteLikelihood π c t ≤ splitBound π c t := by
  rw [← expansion_marginal]
  apply Mix.mean_le (expansion_valid c t ht)
  apply Mix.all_mono (expansion_symbols c t)
  intro u hu
  simpa [splitBound, ← hu] using u.marginal_le π

theorem site_nonneg (π : Stationary σ) (c : τ → Option σ) (t : Tree τ)
    (ht : t.Valid) : 0 ≤ siteLikelihood π c t := by
  rw [← expansion_marginal]
  apply Mix.mean_nonneg (expansion_valid c t ht)
  apply Mix.all_mono (expansion_symbols c t)
  intro u _
  exact u.marginal_nonneg π

/-- The pruning edge operation is exactly summation against the equal-input matrix. -/
theorem edge_kernel (π : Stationary σ) (c : τ → Option σ) (t : Tree τ)
    (p : ℝ) (a : σ) :
    conditional π c (.edge p t) a = ∑ b, transition π p a b * conditional π c t b := by
  simp [transition, add_mul, Finset.sum_add_distrib, conditional, mul_assoc,
    ← Finset.mul_sum]
end F81Alignment
