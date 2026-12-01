module
public import PendantKernel.Defs
@[expose] public section
namespace PendantKernel

private theorem tree_with_leaves (l : List Nat) (hne : l ≠ []) : ∃ T, leaves T = l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨.tip x, rfl⟩
    | cons y ys =>
      obtain ⟨T,hT⟩ := ih (by simp)
      exact ⟨.fork (.tip x) T, by simp [leaves,hT]⟩

theorem valid_exists (V : Finset Nat) (hne : V.Nonempty) : ∃ T, valid V T := by
  classical
  have listNonempty : V.toList ≠ [] := by
    intro h
    have hh : V = ∅ := by simpa using congrArg List.toFinset h
    exact hne.ne_empty hh
  obtain ⟨T,hT⟩ := tree_with_leaves V.toList listNonempty
  refine ⟨T, ?_, ?_⟩
  · rw [hT]; exact Finset.nodup_toList V
  · simp [hT]

theorem optimum_attained (V : Finset Nat) (Q : Table) (mult : Nat → Nat)
    (hne : V.Nonempty) : ∃ T, valid V T ∧ score V Q T mult = optimum V Q mult := by
  classical
  obtain ⟨T,hT⟩ := valid_exists V hne
  have hs : Set.Nonempty {v : Nat | ∃ U, valid V U ∧ score V Q U mult = v} :=
    ⟨score V Q T mult, T, hT, rfl⟩
  exact Nat.sInf_mem hs

theorem optimum_le_score (V : Finset Nat) (Q : Table) (mult : Nat → Nat)
    (T : Tree) (hT : valid V T) : optimum V Q mult ≤ score V Q T mult := by
  exact Nat.sInf_le ⟨T,hT,rfl⟩

theorem le_optimum (V : Finset Nat) (Q : Table) (mult : Nat → Nat) (hne : V.Nonempty)
    (k : Nat) (h : ∀ T, valid V T → k ≤ score V Q T mult) : k ≤ optimum V Q mult := by
  obtain ⟨T,hT,heq⟩ := optimum_attained V Q mult hne
  rw [← heq]
  exact h T hT

end PendantKernel
