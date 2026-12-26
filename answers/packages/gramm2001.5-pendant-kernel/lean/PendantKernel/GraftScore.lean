module
public import PendantKernel.Transversals
public import PendantKernel.GraftData
@[expose] public section
namespace PendantKernel

theorem transversals_as_fibre (V : Finset Nat) (f : Nat → Nat) (S : Finset Nat)
    (hS : S.card = 4) : transversals V f S =
      ((V.powersetCard 4).filter (fun q : Finset Nat => Set.InjOn f q)).filter (fun q => q.image f = S) := by
  classical
  ext q
  rw [mem_transversals]
  simp only [Finset.mem_filter,Finset.mem_powersetCard]
  constructor
  · rintro ⟨sub,im,inj⟩
    have card := Finset.card_image_of_injOn inj
    rw [im,hS] at card
    exact ⟨⟨⟨sub,card.symm⟩,inj⟩,im⟩
  · rintro ⟨⟨⟨sub,card⟩,inj⟩,im⟩
    exact ⟨sub,im,inj⟩

theorem sum_transversals (V R : Finset Nat) (f : Nat → Nat) (maps : ∀ x ∈ V, f x ∈ R)
    (F : Finset Nat → Nat) :
    (∑ q ∈ V.powersetCard 4, if Set.InjOn f q then F (q.image f) else 0) =
      ∑ S ∈ R.powersetCard 4, (∏ r ∈ S, (V.filter (fun x => f x = r)).card)*F S := by
  classical
  let A := (V.powersetCard 4).filter (fun q : Finset Nat => Set.InjOn f q)
  have cover (q : Finset Nat) (hq : q ∈ A) : q.image f ∈ R.powersetCard 4 := by
    obtain ⟨hq,inj⟩ := Finset.mem_filter.mp hq
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hq
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, ?_⟩
    · intro r hr
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
      exact maps x (sub hx)
    · rw [Finset.card_image_of_injOn inj,card]
  have push := Finset.sum_fiberwise_of_maps_to' cover F
  rw [← Finset.sum_filter]
  change (∑ q ∈ A, F (q.image f)) = _
  rw [← push]
  apply Finset.sum_congr rfl
  intro S hS
  rw [← transversals_as_fibre V f S (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_const, nsmul_eq_mul, transversals_card]
  simp

theorem projected_fibre_mass (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (r : Nat) (hr : r ∈ groups.image rep) :
    (V.filter (fun x => project groups x = r)).card = mass groups r := by
  classical
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hr
  have filterEq : V.filter (fun x => project groups x = rep g) = g := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact (project_eq_rep_iff V Q groups good x h.1 g hg).mp h.2
    · intro h
      have hx := partition_group_subset V Q groups good g hg h
      exact ⟨hx,(project_eq_rep_iff V Q groups good x hx g hg).mpr h⟩
  rw [filterEq,mass_rep V Q groups good g hg]

theorem concrete_graft_score (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (roots : Nat → Tree) (U : Tree) (wf : wellFormed V Q) (good : partition V Q groups)
    (input : valid (groups.image rep) U)
    (inner : ∀ g ∈ groups, valid g (roots (rep g)) ∧
      (g.card = 1 ∨ Certified V g Q (roots (rep g)))) :
    valid V (graft roots U) ∧
      score V Q (graft roots U) = score (groups.image rep) Q U (mass groups) := by
  classical
  refine ⟨partition_graft_valid V Q groups roots U good input (fun g hg => (inner g hg).1),?_⟩
  let F : Finset Nat → Nat := fun S => if apart U S (Q S) then 0 else 1
  have cost (q : Finset Nat) (hq : q ∈ V.powersetCard 4) :
      (if apart (graft roots U) q (Q q) then (0 : Nat) else 1) =
        if Set.InjOn (project groups) q then F (q.image (project groups)) else 0 := by
    by_cases inj : Set.InjOn (project groups) q
    · simp only [inj,ite_true,F,
        transversal_apart V Q groups wf good roots U input (fun g hg => (inner g hg).1) q hq inj]
    · simp only [inj,ite_false,repeated_apart V Q groups wf good roots U input inner q hq inj,ite_true]
  calc
    score V Q (graft roots U) =
        ∑ q ∈ V.powersetCard 4,
          if Set.InjOn (project groups) q then F (q.image (project groups)) else 0 := by
      unfold score
      apply Finset.sum_congr rfl
      intro q hq
      simpa using cost q hq
    _ = ∑ S ∈ (groups.image rep).powersetCard 4,
        (∏ r ∈ S, (V.filter (fun x => project groups x = r)).card)*F S :=
      sum_transversals V (groups.image rep) (project groups)
        (project_in_reps V Q groups good) F
    _ = score (groups.image rep) Q U (mass groups) := by
      unfold score
      apply Finset.sum_congr rfl
      intro S hS
      have coeff : (∏ r ∈ S, (V.filter (fun x => project groups x = r)).card) =
          ∏ r ∈ S, mass groups r := by
        apply Finset.prod_congr rfl
        intro r hr
        exact projected_fibre_mass V Q groups good r ((Finset.mem_powersetCard.mp hS).1 hr)
      rw [coeff]
      unfold F
      split <;> simp

end PendantKernel
