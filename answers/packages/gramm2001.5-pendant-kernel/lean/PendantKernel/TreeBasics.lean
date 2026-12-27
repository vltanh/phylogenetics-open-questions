module
public import PendantKernel.Defs
@[expose] public section
namespace PendantKernel

theorem leaves_nonempty (T : Tree) : leaves T ≠ [] := by
  induction T with
  | tip x => simp [leaves]
  | fork A B hA hB => simp [leaves, hA]

theorem clades_subset (T : Tree) (S : Finset Nat) (hS : S ∈ clades T) :
    S ⊆ (leaves T).toFinset := by
  induction T with
  | tip x =>
    have hh : S = {x} := by simpa [clades] using hS
    rw [hh]
    simp [leaves]
  | fork A B hA hB =>
    simp only [clades, List.mem_cons, List.mem_append] at hS
    rcases hS with rfl | hS | hS
    · exact Finset.Subset.rfl
    · exact (hA hS).trans (by simp [leaves])
    · exact (hB hS).trans (by simp [leaves])

theorem close_iff (T : Tree) (a b c : Nat) : close T a b c = true ↔
    ∃ S ∈ clades T, a ∈ S ∧ b ∈ S ∧ c ∉ S := by
  simp [close]

theorem close_cross (A B : Tree) (a b c : Nat)
    (ha : a ∈ leaves A) (hb : b ∈ leaves B) (hc : c ∈ leaves (.fork A B))
    (nd : (leaves (.fork A B)).Nodup) : close (.fork A B) a b c = false := by
  have apart : ∀ a ∈ leaves A, ∀ b ∈ leaves B, a ≠ b := (List.nodup_append.mp nd).2.2
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨S, hS, haS, hbS, hcS⟩ := (close_iff _ _ _ _).mp h
  simp only [clades, List.mem_cons, List.mem_append] at hS
  rcases hS with rfl | hS | hS
  · exact hcS (by simpa using hc)
  · exact apart b (by simpa using clades_subset A S hS hbS) b hb rfl
  · exact apart a ha a (by simpa using clades_subset B S hS haS) rfl

/-- A nontrivial valid rooted certificate has two distinct leaves across its root. -/
theorem root_pair (M : Finset Nat) (R : Tree) (vr : valid M R) (hm : 2 ≤ M.card) :
    ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ ∀ c ∈ M, close R a b c = false := by
  cases R with
  | tip x =>
    have hM : M = {x} := by simpa [valid, leaves] using vr.2.symm
    rw [hM] at hm
    simp at hm
  | fork A B =>
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (leaves_nonempty A)
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (leaves_nonempty B)
    have dis : ∀ a ∈ leaves A, ∀ b ∈ leaves B, a ≠ b := (List.nodup_append.mp vr.1).2.2
    have aM : a ∈ M := by rw [← vr.2]; simp [leaves, ha]
    have bM : b ∈ M := by rw [← vr.2]; simp [leaves, hb]
    refine ⟨a, aM, b, bM, ?_, ?_⟩
    · intro h
      subst b
      exact dis a ha a hb rfl
    · intro c hc
      have hcs : c ∈ (leaves (.fork A B)).toFinset := by
        rw [vr.2]
        exact hc
      exact close_cross A B a b c ha hb (by simpa using hcs) vr.1

end PendantKernel
