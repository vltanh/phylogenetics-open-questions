module
public import PendantKernel.Groups
public import PendantKernel.Restriction
@[expose] public section
namespace PendantKernel

noncomputable section

theorem clades_graft_inner (roots : Nat → Tree) (U : Tree) (i : Nat) (hi : i ∈ leaves U)
    (C : Finset Nat) (hC : C ∈ clades (roots i)) : C ∈ clades (graft roots U) := by
  induction U with
  | tip j =>
    have heq : i = j := by simpa [leaves] using hi
    subst i
    exact hC
  | fork A B hA hB =>
    simp only [leaves, List.mem_append] at hi
    simp only [graft, clades, List.mem_cons, List.mem_append]
    exact Or.inr (hi.elim (fun h => Or.inl (hA h)) (fun h => Or.inr (hB h)))

theorem clades_graft_outer (roots : Nat → Tree) (U : Tree) (C : Finset Nat)
    (hC : C ∈ clades U) :
    C.biUnion (fun i => (leaves (roots i)).toFinset) ∈ clades (graft roots U) := by
  induction U with
  | tip j =>
    have heq : C = {j} := by simpa [clades] using hC
    subst C
    have root_mem (T : Tree) : (leaves T).toFinset ∈ clades T := by
      cases T <;> simp [clades, leaves]
    simpa only [Finset.singleton_biUnion, graft] using root_mem (roots j)
  | fork A B hA hB =>
    simp only [clades, List.mem_cons, List.mem_append] at hC
    simp only [graft, clades, List.mem_cons, List.mem_append]
    rcases hC with rfl | hC | hC
    · exact Or.inl (graft_leaves_set roots (.fork A B)).symm
    · exact Or.inr (Or.inl (hA hC))
    · exact Or.inr (Or.inr (hB hC))

theorem clades_graft_cases (roots : Nat → Tree) (U : Tree) (D : Finset Nat)
    (hD : D ∈ clades (graft roots U)) :
    (∃ C ∈ clades U, D = C.biUnion (fun i => (leaves (roots i)).toFinset)) ∨
    ∃ i ∈ leaves U, D ∈ clades (roots i) := by
  induction U with
  | tip i => exact Or.inr ⟨i, by simp [leaves], hD⟩
  | fork A B hA hB =>
    simp only [graft, clades, List.mem_cons, List.mem_append] at hD
    rcases hD with rfl | hD | hD
    · exact Or.inl ⟨(leaves (.fork A B)).toFinset, by simp [clades],
        graft_leaves_set roots (.fork A B)⟩
    · rcases hA hD with ⟨C,hC,heq⟩ | ⟨i,hi,hD⟩
      · exact Or.inl ⟨C, by simp [clades,hC], heq⟩
      · exact Or.inr ⟨i, by simp [leaves,hi], hD⟩
    · rcases hB hD with ⟨C,hC,heq⟩ | ⟨i,hi,hD⟩
      · exact Or.inl ⟨C, by simp [clades,hC], heq⟩
      · exact Or.inr ⟨i, by simp [leaves,hi], hD⟩

end
end PendantKernel
