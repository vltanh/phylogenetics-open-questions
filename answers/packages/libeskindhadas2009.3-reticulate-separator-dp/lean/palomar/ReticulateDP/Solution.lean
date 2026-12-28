import ReticulateDP.Main

namespace ReticulateDPChallenge
open ReticulateDP ReticulateDP.ScopeBounds
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V S : Type*} [DecidableEq V] {n : ℕ}

theorem distance_spec {n m : ℕ} (H : Host n m) (u v : Fin n) (h : Reach H u v) :
    (∃ w : Walk H u v, w.length = distance H u v) ∧
    ∀ w : Walk H u v, distance H u v ≤ w.length := by
  exact ReticulateDP.distance_spec H u v h

theorem switch_loss_spec {n m : ℕ} (H : Host n m) (t : ℕ) (f : Fin m)
    (h : (landings H t f).Nonempty) :
    (∃ e ∈ landings H t f, losses H e t f = switchLoss H t f) ∧
    ∀ e ∈ landings H t f, switchLoss H t f ≤ losses H e t f := by
  exact ReticulateDP.switch_loss_spec H t f h

theorem endpoint_losses {n m : ℕ} (H : Host n m) (e f : Fin m) :
    losses H e (H.time (H.target e)) f = distance H (H.target e) (H.source f) := by
  exact ReticulateDP.endpoint_losses H e f

theorem interior_same_losses {n m : ℕ} (H : Host n m) (e : Fin m) (t : ℕ)
    (h : t ≠ H.time (H.target e)) : losses H e t e = 0 := by
  exact ReticulateDP.interior_same_losses H e t h

theorem fork_degree_bound {n m p k : ℕ} (M : Model n m p k) (v : Fin p)
    (s : State m k) (cs : Child M v → State m k) (h : forkAllowed M v s cs) :
    (M.children v).card ≤ (outEdges M.host (M.host.target s.1)).card := by
  exact ReticulateDP.fork_degree_bound M v s cs h

theorem local_factor_scope {n m p k : ℕ} (M : Model n m p k) (v : Fin p) :
    (localFactor M v).scope = insert v (M.children v) := by
  exact ReticulateDP.local_factor_scope M v

theorem source_factorization {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (a : Fin p → State m k) :
    total (compile M vertices) a =
      if admissible M vertices a then (score M vertices a : ℕ∞) else ⊤ := by
  exact ReticulateDP.source_factorization M vertices a

theorem finite_score_iff_admissible {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (a : Fin p → State m k) :
    total (compile M vertices) a ≠ ⊤ ↔ admissible M vertices a := by
  exact ReticulateDP.finite_score_iff_admissible M vertices a

theorem guarded_compiler_exact {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (covers : ∀ v, v ∈ vertices) (a : Fin p → State m k) :
    total (guardedCompile M vertices) a = total (compile M vertices) a := by
  exact ReticulateDP.guarded_compiler_exact M vertices covers a

theorem compiler_pruned_message {n m p k : ℕ} (M : Model n m p k)
    (vertices «prefix» : List (Fin p)) (hall : ∀ v, v ∈ vertices)
    (x : Fin p) (hfresh : x ∉ «prefix») (a : Fin p → State m k) :
    (message x (run «prefix» (guardedCompile M vertices))).value a =
      ⨅ s : AllowedState M x,
        total (bucket x (run «prefix» (guardedCompile M vertices)))
          (Function.update a x s.val) := by
  exact ReticulateDP.compiler_pruned_message M vertices «prefix» hall x hfresh a

theorem compiler_pruned_support {n m p k : ℕ} (M : Model n m p k)
    (vertices «prefix» : List (Fin p)) :
    ∀ f ∈ run «prefix» (guardedCompile M vertices),
      DomainGuard (ownAllowed M) f := by
  exact ReticulateDP.compiler_pruned_support M vertices «prefix»

theorem empty_domain_infeasible {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (hall : ∀ v, v ∈ vertices)
    (x : Fin p) (hnone : ∀ s : State m k, ¬ ownAllowed M x s) :
    sourceOptimum M vertices = ⊤ := by
  exact ReticulateDP.empty_domain_infeasible M vertices hall x hnone

theorem step_exact (x : V) (fs : List (Factor V S)) (a : V → S) :
    total (eliminate x fs) a = minimise x (total fs) a := by
  exact ReticulateDP.step_exact x fs a

theorem run_optimum (order : List V) (fs : List (Factor V S)) :
    optimum (run order fs) = optimum fs := by
  exact ReticulateDP.run_optimum order fs

theorem complete_order_exact (order : List V) (fs : List (Factor V S))
    (covers : ∀ v ∈ unionScope fs, v ∈ order) (a : V → S) :
    total (run order fs) a = optimum fs := by
  exact ReticulateDP.complete_order_exact order fs covers a

theorem run_witness [Nonempty S] (order : List V) (fs : List (Factor V S)) (a : V → S) :
    ∃ b, total fs b = total (run order fs) a := by
  exact ReticulateDP.run_witness order fs a

theorem source_optimization {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) : optimum (compile M vertices) = sourceOptimum M vertices := by
  exact ReticulateDP.source_optimization M vertices

theorem guarded_solver_exact {n m p k : ℕ} (M : Model n m p k)
    (vertices order : List (Fin p)) (allVertices : ∀ v, v ∈ vertices)
    (covers : ∀ v ∈ unionScope (guardedCompile M vertices), v ∈ order)
    (a : Fin p → State m k) :
    total (run order (guardedCompile M vertices)) a = sourceOptimum M vertices := by
  exact ReticulateDP.guarded_solver_exact M vertices order allVertices covers a

theorem optimal_association {n m p k : ℕ} (M : Model n m p k)
    (vertices order : List (Fin p)) [Nonempty (State m k)]
    (covers : ∀ v ∈ unionScope (compile M vertices), v ∈ order)
    (a : Fin p → State m k) (hfinite : sourceOptimum M vertices ≠ ⊤) :
    ∃ b : Association M vertices, (score M vertices b.val : ℕ∞) = sourceOptimum M vertices := by
  exact ReticulateDP.optimal_association M vertices order covers a hfinite

theorem controlled_step {R A : Finset V} {children : V → Finset V}
    {ss : List (Finset V)} {x : V}
    (hR : R ⊆ A) (hc : Controlled R A children ss)
    (hx : x ∈ A) (hxR : x ∉ R) (hu : UniqueParents R children)
    (hn : NoLoops children)
    (hparent : ∀ p, x ∈ children p → p ∈ A)
    (hchild : ∀ y ∈ children x, y ∈ A → y ∈ R) :
    Controlled R (A.erase x) children (scopeStep x ss) := by
  exact ReticulateDP.ScopeBounds.controlled_step hR hc hx hxR hu hn hparent hchild

theorem prefix_correct (children : Fin n → Finset (Fin n))
    (R : Finset (Fin n)) (d : ℕ)
    (horder : ∀ p q, q ∈ children p → p.val < q.val)
    (hu : UniqueParents R children) (hd : ∀ p, (children p).card ≤ d)
    (k : ℕ) (hk : k ≤ n) (ss : List (Finset (Fin n)))
    (hc : Controlled R (active R k) children ss) :
    Controlled R R children (runPrefix R k hk ss) ∧
      ∀ b ∈ prefixBuckets R k hk ss, b ≤ R.card + d + 1 := by
  exact ReticulateDP.ScopeBounds.prefix_correct children R d horder hu hd k hk ss hc

theorem elimination_scope_bridge (x : V) (fs : List (Factor V S)) :
    factorScopes (eliminate x fs) = ScopeBounds.scopeStep x (factorScopes fs) := by
  exact ReticulateDP.elimination_scope_bridge x fs

theorem nonretic_scope_bridge {n : ℕ} (R : Finset (Fin n))
    (k : ℕ) (hk : k ≤ n) (fs : List (Factor (Fin n) S)) :
    factorScopes (runNonretic R k hk fs) =
      ScopeBounds.runPrefix R k hk (factorScopes fs) := by
  exact ReticulateDP.nonretic_scope_bridge R k hk fs

theorem nonretic_unique_parent {n : ℕ} (children : Fin n → Finset (Fin n)) :
    ScopeBounds.UniqueParents (reticulations children) children := by
  exact ReticulateDP.nonretic_unique_parent children

theorem guarded_compiler_width {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (d : ℕ)
    (horder : ∀ u v, v ∈ M.children u → u.val < v.val)
    (hd : ∀ u, (M.children u).card ≤ d) :
    (∀ b ∈ ScopeBounds.prefixBuckets (reticulations M.children) p (le_refl p)
      (factorScopes (guardedCompile M vertices)), b ≤ (reticulations M.children).card + d + 1) ∧
    (∀ f ∈ runNonretic (reticulations M.children) p (le_refl p) (guardedCompile M vertices),
      f.scope ⊆ reticulations M.children) := by
  exact ReticulateDP.guarded_compiler_width M vertices d horder hd

theorem boundary_schedule_bound (R : Finset V) (xs : List V) (fs : List (Factor V S))
    (hx : ∀ x ∈ xs, x ∈ R) (hf : ∀ f ∈ fs, f.scope ⊆ R) :
    ∀ b ∈ bucketSizes xs fs, b ≤ R.card := by
  exact ReticulateDP.boundary_schedule_bound R xs fs hx hf

theorem full_order_covers {n : ℕ} (R : Finset (Fin n)) (v : Fin n) : v ∈ fullOrder R := by
  exact ReticulateDP.full_order_covers R v

theorem full_schedule_width {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (d : ℕ)
    (horder : ∀ u v, v ∈ M.children u → u.val < v.val)
    (hd : ∀ u, (M.children u).card ≤ d) :
    ∀ b ∈ bucketSizes (fullOrder (reticulations M.children)) (guardedCompile M vertices),
      b ≤ (reticulations M.children).card + d + 1 := by
  exact ReticulateDP.full_schedule_width M vertices d horder hd

theorem full_schedule_exact {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (allVertices : ∀ v, v ∈ vertices)
    (a : Fin p → State m k) :
    total (run (fullOrder (reticulations M.children)) (guardedCompile M vertices)) a =
      sourceOptimum M vertices := by
  exact ReticulateDP.full_schedule_exact M vertices allVertices a

theorem state_cardinality (m k : ℕ) : Fintype.card (State m k) = m * k := by
  exact ReticulateDP.state_cardinality m k

theorem scope_table_cardinality {v : ℕ} (m k : ℕ) (scope : Finset (Fin v)) :
    Fintype.card (scope → State m k) = (m * k) ^ scope.card := by
  exact ReticulateDP.scope_table_cardinality m k scope

theorem pruned_table_cardinality {n m p k : ℕ} (M : Model n m p k)
    (scope : Finset (Fin p)) :
    Fintype.card ((v : scope) → AllowedState M v.val) =
      ∏ v : scope, Fintype.card (AllowedState M v.val) := by
  exact ReticulateDP.pruned_table_cardinality M scope

theorem pruned_table_bound {n m p k : ℕ} (M : Model n m p k)
    (scope : Finset (Fin p)) (D : ℕ)
    (hD : ∀ v, Fintype.card (AllowedState M v) ≤ D) :
    Fintype.card ((v : scope) → AllowedState M v.val) ≤ D ^ scope.card := by
  exact ReticulateDP.pruned_table_bound M scope D hD

theorem fixed_time_domain_bound {n m p k : ℕ} (M : Model n m p k)
    (v : Fin p) (ht : M.earliest v = M.latest v) :
    Fintype.card (AllowedState M v) ≤ m := by
  exact ReticulateDP.fixed_time_domain_bound M v ht

end
end ReticulateDPChallenge
