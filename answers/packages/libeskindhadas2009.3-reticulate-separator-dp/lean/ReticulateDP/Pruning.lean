import ReticulateDP.Schedule

/-!
The numerical elimination library minimizes over one common state universe.
The implementation stores only the valid domain of each vertex.  This module
proves the bridge: every factor and every message is top outside its local
domains, and each relevant minimization equals minimization over the subtype.
No nonemptiness of the pruned domain is assumed in the minimum identity.
-/
namespace ReticulateDP
noncomputable section

variable {V S : Type*} [DecidableEq V]

def DomainGuard (allowed : V → S → Prop) (f : Factor V S) : Prop :=
  ∀ a v, v ∈ f.scope → ¬ allowed v (a v) → f.value a = ⊤

theorem guarded_factor_domain_guard {n m p k : ℕ} (M : Model n m p k)
    (v : Fin p) : DomainGuard (ownAllowed M) (guardedFactor M v) := by
  intro a q hq hbad
  have hg : ¬ guardAt M v a := fun h => hbad (h q hq)
  simp only [guardedFactor, if_neg hg]

theorem guarded_compile_domain_guard {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) :
    ∀ f ∈ guardedCompile M vertices, DomainGuard (ownAllowed M) f := by
  intro f hf
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 hf
  exact guarded_factor_domain_guard M v

theorem finite_entry_allowed (allowed : V → S → Prop) (f : Factor V S)
    (hf : DomainGuard allowed f) (a : V → S) (hfinite : f.value a ≠ ⊤) :
    ∀ v ∈ f.scope, allowed v (a v) := by
  classical
  intro v hv
  by_contra hbad
  exact hfinite (hf a v hv hbad)

theorem message_domain_guard (allowed : V → S → Prop) (x : V)
    (fs : List (Factor V S))
    (hg : ∀ f ∈ fs, DomainGuard allowed f) :
    DomainGuard allowed (message x fs) := by
  intro a v hv hbad
  have he := Finset.mem_erase.1 hv
  have hvx : v ≠ x := he.1
  have hvb : v ∈ unionScope (bucket x fs) := by
    simpa [bucketScope, hvx] using he.2
  obtain ⟨f, hfb, hfv⟩ := (mem_unionScope v _).1 hvb
  have hf : f ∈ fs := (List.mem_filter.1 hfb).1
  have htop : ∀ s : S,
      total (bucket x fs) (Function.update a x s) = ⊤ := by
    intro s
    apply total_top_of_mem _ _ f hfb
    apply hg f hf (Function.update a x s) v hfv
    simpa [Function.update, hvx] using hbad
  change (⨅ s : S, total (bucket x fs) (Function.update a x s)) = ⊤
  simp only [htop, iInf_top]

theorem eliminate_domain_guard (allowed : V → S → Prop) (x : V)
    (fs : List (Factor V S))
    (hg : ∀ f ∈ fs, DomainGuard allowed f) :
    ∀ f ∈ eliminate x fs, DomainGuard allowed f := by
  intro f hf
  rcases List.mem_append.1 hf with ho | hm
  · exact hg f (List.mem_filter.1 ho).1
  · have he : f = message x fs := by simpa using hm
    subst f
    exact message_domain_guard allowed x fs hg

theorem run_domain_guard (allowed : V → S → Prop) (order : List V)
    (fs : List (Factor V S))
    (hg : ∀ f ∈ fs, DomainGuard allowed f) :
    ∀ f ∈ run order fs, DomainGuard allowed f := by
  induction order generalizing fs with
  | nil => exact hg
  | cons x xs ih =>
    exact ih (eliminate x fs) (eliminate_domain_guard allowed x fs hg)

/-- Scope bookkeeping is exact: an uneliminated variable cannot disappear. -/
theorem scope_eliminate_iff (x v : V) (fs : List (Factor V S)) :
    v ∈ unionScope (eliminate x fs) ↔ v ∈ unionScope fs ∧ v ≠ x := by
  constructor
  · exact scope_eliminate x v fs
  · rintro ⟨hv, hvx⟩
    obtain ⟨f, hf, hfv⟩ := (mem_unionScope v fs).1 hv
    by_cases hx : x ∈ f.scope
    · apply (mem_unionScope v _).2
      refine ⟨message x fs, List.mem_append.2 (Or.inr (by simp)), ?_⟩
      apply Finset.mem_erase.2
      refine ⟨hvx, Finset.mem_insert_of_mem ?_⟩
      exact (mem_unionScope v _).2 ⟨f, List.mem_filter.2 ⟨hf,decide_eq_true hx⟩, hfv⟩
    · exact (mem_unionScope v _).2
        ⟨f, List.mem_append.2 (Or.inl (List.mem_filter.2 ⟨hf,decide_eq_true hx⟩)), hfv⟩

theorem scope_run_iff (order : List V) (fs : List (Factor V S)) (v : V) :
    v ∈ unionScope (run order fs) ↔ v ∈ unionScope fs ∧ v ∉ order := by
  induction order generalizing fs with
  | nil => simp [run]
  | cons x xs ih =>
    rw [run, ih, scope_eliminate_iff]
    simp only [List.mem_cons, not_or, and_assoc]

theorem guarded_compiler_scope_all {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (hall : ∀ v, v ∈ vertices) (v : Fin p) :
    v ∈ unionScope (guardedCompile M vertices) := by
  exact (mem_unionScope v _).2
    ⟨guardedFactor M v, List.mem_map.2 ⟨v,hall v,rfl⟩,
      Finset.mem_insert_self _ _⟩

theorem invalid_bucket_candidate (allowed : V → S → Prop) (x : V)
    (fs : List (Factor V S)) (hg : ∀ f ∈ fs, DomainGuard allowed f)
    (hx : x ∈ unionScope fs) (a : V → S) (s : S)
    (hs : ¬ allowed x s) :
    total (bucket x fs) (Function.update a x s) = ⊤ := by
  obtain ⟨f, hf, hfx⟩ := (mem_unionScope x fs).1 hx
  apply total_top_of_mem _ _ f (List.mem_filter.2 ⟨hf,decide_eq_true hfx⟩)
  apply hg f hf (Function.update a x s) x hfx
  simpa using hs

/-- The message is exactly the minimum over the valid states of x.
This also covers an empty domain: both infima then equal top. -/
theorem message_pruned_minimum (allowed : V → S → Prop) (x : V)
    (fs : List (Factor V S)) (hg : ∀ f ∈ fs, DomainGuard allowed f)
    (hx : x ∈ unionScope fs) (a : V → S) :
    (message x fs).value a =
      ⨅ s : {s : S // allowed x s},
        total (bucket x fs) (Function.update a x s.val) := by
  classical
  change (⨅ s : S, total (bucket x fs) (Function.update a x s)) = _
  apply le_antisymm
  · exact le_iInf (fun s => iInf_le _ s.val)
  · apply le_iInf
    intro s
    by_cases hs : allowed x s
    · exact iInf_le _ (⟨s,hs⟩ : {s : S // allowed x s})
    · rw [invalid_bucket_candidate allowed x fs hg hx a s hs]
      exact le_top

/-- At any fresh variable in a concrete compiler run, the implementation's
domain-restricted minimum is the formal unrestricted message. -/
theorem compiler_pruned_message {n m p k : ℕ} (M : Model n m p k)
    (vertices «prefix» : List (Fin p)) (hall : ∀ v, v ∈ vertices)
    (x : Fin p) (hfresh : x ∉ «prefix») (a : Fin p → State m k) :
    (message x (run «prefix» (guardedCompile M vertices))).value a =
      ⨅ s : AllowedState M x,
        total (bucket x (run «prefix» (guardedCompile M vertices)))
          (Function.update a x s.val) := by
  apply message_pruned_minimum (ownAllowed M) x
    (run «prefix» (guardedCompile M vertices))
  · exact run_domain_guard (ownAllowed M) «prefix» _ (guarded_compile_domain_guard M vertices)
  · exact (scope_run_iff «prefix» _ x).2
      ⟨guarded_compiler_scope_all M vertices hall x, hfresh⟩

/-- Every retained factor has precisely the promised domain guard, including
messages produced after arbitrary elimination prefixes. -/
theorem compiler_pruned_support {n m p k : ℕ} (M : Model n m p k)
    (vertices «prefix» : List (Fin p)) :
    ∀ f ∈ run «prefix» (guardedCompile M vertices),
      DomainGuard (ownAllowed M) f :=
  run_domain_guard (ownAllowed M) «prefix» _ (guarded_compile_domain_guard M vertices)

/-- The implementation's immediate infeasibility return on an empty domain
is valid before any tables or elimination order are constructed. -/
theorem empty_domain_infeasible {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (hall : ∀ v, v ∈ vertices)
    (x : Fin p) (hnone : ∀ s : State m k, ¬ ownAllowed M x s) :
    sourceOptimum M vertices = ⊤ := by
  apply le_antisymm le_top
  apply le_iInf
  intro a
  exact False.elim (hnone (a.val x) (a.property x (hall x)).1)

end
end ReticulateDP
