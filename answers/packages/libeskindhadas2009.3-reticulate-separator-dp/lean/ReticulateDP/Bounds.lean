import ReticulateDP.Semantics
import ReticulateDP.ScopeBounds

namespace ReticulateDP
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V S : Type*} [DecidableEq V]

def factorScopes (fs : List (Factor V S)) : List (Finset V) := fs.map Factor.scope

theorem scope_union_bridge (fs : List (Factor V S)) :
    ScopeBounds.scopeUnion (factorScopes fs) = unionScope fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.scope ∪ ScopeBounds.scopeUnion (factorScopes fs) = f.scope ∪ unionScope fs
    rw [ih]

theorem bucket_scopes_bridge (x : V) (fs : List (Factor V S)) :
    factorScopes (bucket x fs) = (factorScopes fs).filter (fun s => x ∈ s) := by
  induction fs with
  | nil => simp [factorScopes, bucket]
  | cons f fs ih =>
    by_cases h : x ∈ f.scope
    · simpa [factorScopes, bucket, h] using congrArg (List.cons f.scope) ih
    · simpa [factorScopes, bucket, h] using ih

theorem outside_scopes_bridge (x : V) (fs : List (Factor V S)) :
    factorScopes (outside x fs) = (factorScopes fs).filter (fun s => x ∉ s) := by
  induction fs with
  | nil => simp [factorScopes, outside]
  | cons f fs ih =>
    by_cases h : x ∈ f.scope
    · simpa [factorScopes, outside, h] using ih
    · simpa [factorScopes, outside, h] using congrArg (List.cons f.scope) ih

theorem bucket_scope_bridge (x : V) (fs : List (Factor V S)) :
    ScopeBounds.scopeBag x (factorScopes fs) = bucketScope x fs := by
  rw [ScopeBounds.scopeBag, ← bucket_scopes_bridge, scope_union_bridge]
  rfl

theorem elimination_scope_bridge (x : V) (fs : List (Factor V S)) :
    factorScopes (eliminate x fs) = ScopeBounds.scopeStep x (factorScopes fs) := by
  simp only [eliminate, factorScopes, List.map_append, List.map_cons, List.map_nil, message]
  change factorScopes (outside x fs) ++ [(bucketScope x fs).erase x] = _
  rw [outside_scopes_bridge, ← bucket_scope_bridge]
  rfl

def runNonretic {n : ℕ} (R : Finset (Fin n)) : (k : ℕ) → k ≤ n →
    List (Factor (Fin n) S) → List (Factor (Fin n) S)
  | 0, _, fs => fs
  | k+1, hk, fs =>
    let x : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
    runNonretic R k (Nat.le_of_lt (Nat.lt_of_succ_le hk)) (if x ∈ R then fs else eliminate x fs)

theorem nonretic_scope_bridge {n : ℕ} (R : Finset (Fin n))
    (k : ℕ) (hk : k ≤ n) (fs : List (Factor (Fin n) S)) :
    factorScopes (runNonretic R k hk fs) =
      ScopeBounds.runPrefix R k hk (factorScopes fs) := by
  induction k generalizing fs with
  | zero => rfl
  | succ k ih =>
    let x : Fin n := ⟨k, by omega⟩
    by_cases h : x ∈ R
    · simpa [runNonretic, ScopeBounds.runPrefix, x, h] using ih (by omega) fs
    · simpa [runNonretic, ScopeBounds.runPrefix, x, h, elimination_scope_bridge]
        using ih (by omega) (eliminate x fs)

def parentSet {n : ℕ} (children : Fin n → Finset (Fin n)) (q : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun p => q ∈ children p)

def reticulations {n : ℕ} (children : Fin n → Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun q => 2 ≤ (parentSet children q).card)

theorem nonretic_unique_parent {n : ℕ} (children : Fin n → Finset (Fin n)) :
    ScopeBounds.UniqueParents (reticulations children) children := by
  intro x hx p q hp hq
  by_contra hne
  have hsub : ({p, q} : Finset (Fin n)) ⊆ parentSet children x := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [parentSet, hp, hq]
  have hc := Finset.card_le_card hsub
  have hcard : 2 ≤ (parentSet children x).card := by simpa [hne] using hc
  exact hx (by simp [reticulations, hcard])

theorem compiler_family_scopes {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) :
    ∀ s ∈ factorScopes (compile M vertices), ∃ v, s ⊆ ScopeBounds.family M.children v := by
  intro s hs
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 hf
  exact ⟨v, Finset.Subset.refl _⟩

theorem reticulate_compiler_width {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (d : ℕ)
    (horder : ∀ u v, v ∈ M.children u → u.val < v.val)
    (hd : ∀ u, (M.children u).card ≤ d) :
    (∀ b ∈ ScopeBounds.prefixBuckets (reticulations M.children) p (le_refl p)
      (factorScopes (compile M vertices)), b ≤ (reticulations M.children).card + d + 1) ∧
    (∀ f ∈ runNonretic (reticulations M.children) p (le_refl p) (compile M vertices),
      f.scope ⊆ reticulations M.children) := by
  have h := ScopeBounds.reticulation_schedule_width M.children (reticulations M.children) d
    horder (nonretic_unique_parent M.children) hd (factorScopes (compile M vertices))
    (compiler_family_scopes M vertices)
  refine ⟨h.1, ?_⟩
  intro f hf
  apply h.2
  rw [← nonretic_scope_bridge]
  exact List.mem_map.2 ⟨f, hf, rfl⟩

theorem state_cardinality (m k : ℕ) : Fintype.card (State m k) = m * k := by
  simp [State]

theorem scope_table_cardinality {v : ℕ} (m k : ℕ) (scope : Finset (Fin v)) :
    Fintype.card (scope → State m k) = (m * k) ^ scope.card := by
  simp [State]

theorem guarded_family_scopes {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) :
    ∀ s ∈ factorScopes (guardedCompile M vertices), ∃ v, s ⊆ ScopeBounds.family M.children v := by
  intro s hs
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 hf
  exact ⟨v, Finset.Subset.refl _⟩

theorem guarded_compiler_width {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (d : ℕ)
    (horder : ∀ u v, v ∈ M.children u → u.val < v.val)
    (hd : ∀ u, (M.children u).card ≤ d) :
    (∀ b ∈ ScopeBounds.prefixBuckets (reticulations M.children) p (le_refl p)
      (factorScopes (guardedCompile M vertices)), b ≤ (reticulations M.children).card + d + 1) ∧
    (∀ f ∈ runNonretic (reticulations M.children) p (le_refl p) (guardedCompile M vertices),
      f.scope ⊆ reticulations M.children) := by
  have h := ScopeBounds.reticulation_schedule_width M.children (reticulations M.children) d
    horder (nonretic_unique_parent M.children) hd (factorScopes (guardedCompile M vertices))
    (guarded_family_scopes M vertices)
  refine ⟨h.1, ?_⟩
  intro f hf
  apply h.2
  rw [← nonretic_scope_bridge]
  exact List.mem_map.2 ⟨f, hf, rfl⟩

theorem pruned_table_cardinality {n m p k : ℕ} (M : Model n m p k)
    (scope : Finset (Fin p)) :
    Fintype.card ((v : scope) → AllowedState M v.val) =
      ∏ v : scope, Fintype.card (AllowedState M v.val) := by
  exact Fintype.card_pi

theorem pruned_table_bound {n m p k : ℕ} (M : Model n m p k)
    (scope : Finset (Fin p)) (D : ℕ)
    (hD : ∀ v, Fintype.card (AllowedState M v) ≤ D) :
    Fintype.card ((v : scope) → AllowedState M v.val) ≤ D ^ scope.card := by
  rw [pruned_table_cardinality]
  calc
    (∏ v : scope, Fintype.card (AllowedState M v.val)) ≤ ∏ _v : scope, D :=
      Finset.prod_le_prod (fun v _ => hD v.val)
    _ = D ^ scope.card := by simp

end
end ReticulateDP
