import Mathlib

/-! Finite-scope min-plus elimination. No phylogenetic cost oracle is assumed:
    the concrete compiler is in Semantics.lean. -/
namespace ReticulateDP
noncomputable section

variable {V S : Type*} [DecidableEq V]

def Supported (scope : Finset V) (f : (V → S) → ℕ∞) : Prop :=
  ∀ a b, (∀ v ∈ scope, a v = b v) → f a = f b

structure Factor (V S : Type*) [DecidableEq V] where
  scope : Finset V
  value : (V → S) → ℕ∞
  supported : Supported scope value

def total (fs : List (Factor V S)) (a : V → S) : ℕ∞ :=
  (fs.map (fun f => f.value a)).sum

def bucket (x : V) (fs : List (Factor V S)) : List (Factor V S) :=
  fs.filter (fun f => x ∈ f.scope)

def outside (x : V) (fs : List (Factor V S)) : List (Factor V S) :=
  fs.filter (fun f => x ∉ f.scope)

def unionScope (fs : List (Factor V S)) : Finset V :=
  fs.foldr (fun f s => f.scope ∪ s) ∅

def bucketScope (x : V) (fs : List (Factor V S)) : Finset V :=
  insert x (unionScope (bucket x fs))

theorem mem_unionScope (v : V) (fs : List (Factor V S)) :
    v ∈ unionScope fs ↔ ∃ f ∈ fs, v ∈ f.scope := by
  induction fs with
  | nil => simp [unionScope]
  | cons f fs ih =>
    change v ∈ f.scope ∪ unionScope fs ↔ _
    simp [ih, or_and_right, exists_or]

theorem scope_subset_union {f : Factor V S} {fs : List (Factor V S)}
    (hf : f ∈ fs) : f.scope ⊆ unionScope fs := by
  intro v hv
  exact (mem_unionScope v fs).2 ⟨f, hf, hv⟩

theorem total_append (fs gs : List (Factor V S)) (a : V → S) :
    total (fs ++ gs) a = total fs a + total gs a := by
  simp [total]

theorem bucket_split (x : V) (fs : List (Factor V S)) (a : V → S) :
    total fs a = total (bucket x fs) a + total (outside x fs) a := by
  induction fs with
  | nil => simp [total, bucket, outside]
  | cons f fs ih =>
    by_cases h : x ∈ f.scope
    · simp [total, bucket, outside, h, total] at ih ⊢
      simpa [add_assoc] using congrArg (fun z => f.value a + z) ih
    · simp [total, bucket, outside, h, total] at ih ⊢
      simpa [add_assoc, add_comm, add_left_comm] using congrArg (fun z => f.value a + z) ih

theorem total_supported (fs : List (Factor V S)) :
    Supported (unionScope fs) (total fs) := by
  intro a b hab
  unfold total
  congr 1
  apply List.map_congr_left
  intro f hf
  exact f.supported a b (fun v hv => hab v (scope_subset_union hf hv))

theorem outside_update (x : V) (fs : List (Factor V S)) (a : V → S) (s : S) :
    total (outside x fs) (Function.update a x s) = total (outside x fs) a := by
  apply total_supported
  intro v hv
  obtain ⟨f, hf, hfv⟩ := (mem_unionScope v _).1 hv
  have hfx : x ∉ f.scope := of_decide_eq_true (List.mem_filter.1 hf).2
  have hvx : v ≠ x := by intro h; subst v; exact hfx hfv
  simp [Function.update, hvx]

def minimise (x : V) (f : (V → S) → ℕ∞) (a : V → S) : ℕ∞ :=
  ⨅ s : S, f (Function.update a x s)

def messageValue (x : V) (fs : List (Factor V S)) : (V → S) → ℕ∞ :=
  minimise x (total (bucket x fs))

theorem message_supported (x : V) (fs : List (Factor V S)) :
    Supported ((bucketScope x fs).erase x) (messageValue x fs) := by
  intro a b hab
  apply iInf_congr
  intro s
  apply total_supported
  intro v hv
  by_cases hvx : v = x
  · subst v; simp
  · have hmem : v ∈ (bucketScope x fs).erase x := by
      simp [bucketScope, hvx, hv]
    simp [Function.update, hvx, hab v hmem]

def message (x : V) (fs : List (Factor V S)) : Factor V S where
  scope := (bucketScope x fs).erase x
  value := messageValue x fs
  supported := message_supported x fs

def eliminate (x : V) (fs : List (Factor V S)) : List (Factor V S) :=
  outside x fs ++ [message x fs]

theorem step_exact (x : V) (fs : List (Factor V S)) (a : V → S) :
    total (eliminate x fs) a = minimise x (total fs) a := by
  rw [eliminate, total_append]
  simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, message]
  change total (outside x fs) a + (⨅ s, total (bucket x fs) (Function.update a x s)) = _
  rw [ENat.add_iInf]
  apply iInf_congr
  intro s
  rw [bucket_split x fs, outside_update]
  exact add_comm _ _

def optimum (fs : List (Factor V S)) : ℕ∞ := ⨅ a : V → S, total fs a

theorem optimum_eliminate (x : V) (fs : List (Factor V S)) :
    optimum (eliminate x fs) = optimum fs := by
  simp only [optimum, step_exact, minimise]
  apply le_antisymm
  · refine le_iInf (fun a => ?_)
    refine iInf_le_of_le a (iInf_le_of_le (a x) ?_)
    simp
  · exact le_iInf (fun a => le_iInf (fun s => iInf_le _ (Function.update a x s)))

def run (order : List V) (fs : List (Factor V S)) : List (Factor V S) :=
  match order with
  | [] => fs
  | x :: xs => run xs (eliminate x fs)

theorem run_optimum (order : List V) (fs : List (Factor V S)) :
    optimum (run order fs) = optimum fs := by
  induction order generalizing fs with
  | nil => rfl
  | cons x xs ih =>
    rw [run, ih, optimum_eliminate]

theorem scope_eliminate (x v : V) (fs : List (Factor V S))
    (hv : v ∈ unionScope (eliminate x fs)) : v ∈ unionScope fs ∧ v ≠ x := by
  obtain ⟨f, hf, hfv⟩ := (mem_unionScope v _).1 hv
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨hfs, hfx⟩ := List.mem_filter.1 hf
    refine ⟨scope_subset_union hfs hfv, ?_⟩
    intro h; subst v; exact (of_decide_eq_true hfx) hfv
  · have heq : f = message x fs := by simpa using hf
    subst f
    have hs := Finset.mem_erase.1 hfv
    refine ⟨?_, hs.1⟩
    have hb : v ∈ unionScope (bucket x fs) := by
      simpa [bucketScope, hs.1] using hs.2
    obtain ⟨g, hg, hgv⟩ := (mem_unionScope v _).1 hb
    exact scope_subset_union (List.mem_filter.1 hg).1 hgv

theorem scope_run (order : List V) (fs : List (Factor V S)) {v : V}
    (hv : v ∈ unionScope (run order fs)) : v ∈ unionScope fs ∧ v ∉ order := by
  induction order generalizing fs with
  | nil => exact ⟨hv, by simp⟩
  | cons x xs ih =>
    have h := ih (eliminate x fs) hv
    have h' := scope_eliminate x v fs h.1
    exact ⟨h'.1, by simp [h'.2, h.2]⟩

theorem run_constant (order : List V) (fs : List (Factor V S))
    (covers : ∀ v ∈ unionScope fs, v ∈ order) (a b : V → S) :
    total (run order fs) a = total (run order fs) b := by
  apply total_supported
  intro v hv
  have h := scope_run order fs hv
  exact False.elim (h.2 (covers v h.1))

theorem complete_order_exact (order : List V) (fs : List (Factor V S))
    (covers : ∀ v ∈ unionScope fs, v ∈ order) (a : V → S) :
    total (run order fs) a = optimum fs := by
  rw [← run_optimum order fs]
  apply le_antisymm
  · apply le_iInf
    intro b
    exact le_of_eq (run_constant order fs covers a b)
  · exact iInf_le _ a

theorem enat_inf_attained [Nonempty S] (f : S → ℕ∞) : ∃ s, f s = ⨅ t, f t := by
  by_cases h : (⨅ t, f t) = ⊤
  · let s : S := Classical.choice inferInstance
    refine ⟨s, ?_⟩
    apply le_antisymm
    · rw [h]; exact le_top
    · exact iInf_le _ s
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
    obtain ⟨⟨s, hs⟩, _⟩ := (ENat.iInf_eq_natCast_iff).1 hn.symm
    exact ⟨s, hs.trans hn⟩

theorem step_witness [Nonempty S] (x : V) (fs : List (Factor V S)) (a : V → S) :
    ∃ s, total fs (Function.update a x s) = total (eliminate x fs) a := by
  rw [step_exact]
  exact enat_inf_attained (fun s => total fs (Function.update a x s))

theorem run_witness [Nonempty S] (order : List V) (fs : List (Factor V S)) (a : V → S) :
    ∃ b, total fs b = total (run order fs) a := by
  induction order generalizing fs with
  | nil => exact ⟨a, rfl⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := ih (eliminate x fs)
    obtain ⟨s, hs⟩ := step_witness x fs b
    exact ⟨Function.update b x s, hs.trans hb⟩

theorem total_top_of_mem (fs : List (Factor V S)) (a : V → S) (f : Factor V S)
    (hf : f ∈ fs) (ht : f.value a = ⊤) : total fs a = ⊤ := by
  induction fs with
  | nil => simp at hf
  | cons g gs ih =>
    rcases List.mem_cons.1 hf with h | h
    · subst g; simp [total, ht]
    · change g.value a + total gs a = ⊤
      rw [ih h]
      simp

end
end ReticulateDP
