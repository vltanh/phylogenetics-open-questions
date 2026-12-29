module
public import PendantKernel.FivePattern
public import PendantKernel.SharpConstruction
public import PendantKernel.Quotient
@[expose] public section
namespace PendantKernel

def sharpGroups (M : Finset Nat) : Finset (Finset Nat) := insert M (anchorTaxa.image (fun i => {i}))

theorem sharpGroups_partition (M : Finset Nat) (Q : Table) (dis : Disjoint M anchorTaxa)
    (hne : M.Nonempty) (groupCert : M.card = 1 ∨ ∃ R, Certified (M ∪ anchorTaxa) M Q R) :
    partition (M ∪ anchorTaxa) Q (sharpGroups M) := by
  classical
  refine ⟨?_,?_,?_⟩
  · simp [sharpGroups,Finset.biUnion_insert,Finset.image_biUnion,Finset.biUnion_singleton_eq_self]
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact ⟨hne,groupCert⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
      exact ⟨by simp,Or.inl (by simp)⟩
  · intro g hg h hh hne'
    rcases Finset.mem_insert.mp hg with hgEq | hgSmall
    · subst g
      rcases Finset.mem_insert.mp hh with hhEq | hhSmall
      · exact (hne' hhEq.symm).elim
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hhSmall
        apply Finset.disjoint_left.mpr
        intro x hx hy
        have eq : x = i := Finset.mem_singleton.mp hy
        exact Finset.disjoint_left.mp dis (eq ▸ hx) hi
    · rcases Finset.mem_insert.mp hh with hhEq | hhSmall
      · subst h
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hgSmall
        apply Finset.disjoint_left.mpr
        intro x hx hy
        have eq : x = i := Finset.mem_singleton.mp hx
        exact Finset.disjoint_left.mp dis (eq ▸ hy) hi
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hgSmall
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hhSmall
        have ij : i ≠ j := by intro heq; subst j; exact hne' rfl
        simp [ij]

theorem sharpGroups_reps (M : Finset Nat) : (sharpGroups M).image rep = fiveTaxa (rep M) := by
  simp [sharpGroups,fiveTaxa,anchorTaxa,Finset.image_image,Function.comp_def,rep_singleton]

theorem sharpGroups_mass (M : Finset Nat) (Q : Table) (dis : Disjoint M anchorTaxa)
    (hne : M.Nonempty) (groupCert : M.card = 1 ∨ ∃ R, Certified (M ∪ anchorTaxa) M Q R)
    (i : Nat) (hi : i ∈ (sharpGroups M).image rep) :
    mass (sharpGroups M) i = sharpMassAt (rep M) M.card i := by
  classical
  have good := sharpGroups_partition M Q dis hne groupCert
  by_cases h : i = rep M
  · subst i
    rw [mass_rep (M ∪ anchorTaxa) Q (sharpGroups M) good M (Finset.mem_insert_self _ _)]
    simp [sharpMassAt]
  · have small : i ∈ anchorTaxa := by
      rw [sharpGroups_reps] at hi
      exact (Finset.mem_insert.mp hi).resolve_left h
    have single : ({i} : Finset Nat) ∈ sharpGroups M := by
      change ({i} : Finset Nat) ∈ insert M (anchorTaxa.image (fun j : Nat => ({j} : Finset Nat)))
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ small)
    have eq := mass_rep (M ∪ anchorTaxa) Q (sharpGroups M) good {i} single
    simpa [rep_singleton,sharpMassAt,h] using eq

theorem score_mult_congr (V : Finset Nat) (Q : Table) (T : Tree) (f g : Nat → Nat)
    (agree : ∀ i ∈ V, f i = g i) : score V Q T f = score V Q T g := by
  classical
  unfold score
  apply Finset.sum_congr rfl
  intro q hq
  have prod : (∏ i ∈ q, f i) = ∏ i ∈ q, g i := Finset.prod_congr rfl
    (fun i hi => agree i ((Finset.mem_powersetCard.mp hq).1 hi))
  rw [prod]

theorem optimum_mult_congr (V : Finset Nat) (Q : Table) (f g : Nat → Nat)
    (agree : ∀ i ∈ V, f i = g i) : optimum V Q f = optimum V Q g := by
  unfold optimum
  congr 1
  ext n
  constructor
  · rintro ⟨T,hT,cost⟩
    exact ⟨T,hT,(score_mult_congr V Q T f g agree).symm.trans cost⟩
  · rintro ⟨T,hT,cost⟩
    exact ⟨T,hT,(score_mult_congr V Q T f g agree).trans cost⟩

theorem sharp_module_value (M : Finset Nat) (Q : Table) (dis : Disjoint M anchorTaxa)
    (hne : M.Nonempty) (wf : wellFormed (M ∪ anchorTaxa) Q)
    (groupCert : M.card = 1 ∨ ∃ R, Certified (M ∪ anchorTaxa) M Q R)
    (pattern : ∀ x ∈ M, FivePattern Q x) : optimum (M ∪ anchorTaxa) Q = M.card := by
  have good := sharpGroups_partition M Q dis hne groupCert
  have repM := rep_mem M hne
  have hr : 4 ≤ rep M := by
    have hn : rep M ∉ anchorTaxa := fun h => Finset.disjoint_left.mp dis repM h
    simp only [anchorTaxa,Finset.mem_range] at hn
    omega
  calc
    _ = optimum ((sharpGroups M).image rep) Q (mass (sharpGroups M)) :=
      quotient_exact (M ∪ anchorTaxa) Q (sharpGroups M) (hne.mono Finset.subset_union_left) wf good
    _ = optimum ((sharpGroups M).image rep) Q (sharpMassAt (rep M) M.card) :=
      optimum_mult_congr _ Q _ _ (sharpGroups_mass M Q dis hne groupCert)
    _ = optimum (fiveTaxa (rep M)) Q (sharpMassAt (rep M) M.card) := by rw [sharpGroups_reps]
    _ = M.card := sharpAt_optimum Q (rep M) M.card hr (pattern _ repM)

end PendantKernel
