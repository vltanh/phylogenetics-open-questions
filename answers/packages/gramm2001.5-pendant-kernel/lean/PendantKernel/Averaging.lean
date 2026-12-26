module
public import PendantKernel.SelectorExtensions
@[expose] public section
namespace PendantKernel

theorem quartet_subset_filter (V W : Finset Nat) (sub : W ⊆ V) :
    W.powersetCard 4 = (V.powersetCard 4).filter (fun q => q ⊆ W) := by
  classical
  ext q
  simp only [Finset.mem_powersetCard,Finset.mem_filter]
  constructor
  · rintro ⟨qW,card⟩
    exact ⟨⟨qW.trans sub,card⟩,qW⟩
  · rintro ⟨⟨qV,card⟩,qW⟩
    exact ⟨qW,card⟩

theorem observed_sum (V R : Finset Nat) (f : Nat → Nat) (maps : ∀ x ∈ V, f x ∈ R)
    (Q : Table) (T : Tree) :
    (∑ W ∈ transversals V f R, observedCost V f Q T W) =
      (transversals V f R).card *
        ∑ q ∈ V.powersetCard 4, if Set.InjOn f q then quartetError Q T q else 0 := by
  classical
  have rewriteW (W : Finset Nat) (hW : W ∈ transversals V f R) :
      observedCost V f Q T W =
        ∑ q ∈ V.powersetCard 4, if q ⊆ W then
          fibreWeight V f (q.image f)*quartetError Q T q else 0 := by
    unfold observedCost
    rw [quartet_subset_filter V W ((mem_transversals V f R W).mp hW).1,Finset.sum_filter]
  calc
    _ = ∑ W ∈ transversals V f R, ∑ q ∈ V.powersetCard 4,
        if q ⊆ W then fibreWeight V f (q.image f)*quartetError Q T q else 0 :=
      Finset.sum_congr rfl rewriteW
    _ = ∑ q ∈ V.powersetCard 4, ∑ W ∈ transversals V f R,
        if q ⊆ W then fibreWeight V f (q.image f)*quartetError Q T q else 0 := Finset.sum_comm
    _ = ∑ q ∈ V.powersetCard 4,
        ((selectorExtensions V f R q).card * fibreWeight V f (q.image f))*quartetError Q T q := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [← Finset.sum_filter]
      change (∑ _ ∈ selectorExtensions V f R q,
        fibreWeight V f (q.image f)*quartetError Q T q) = _
      simp [Finset.sum_const,nsmul_eq_mul,Nat.mul_assoc]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases inj : Set.InjOn f q
      · have qmaps : q.image f ⊆ R := by
          intro r hr
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
          exact maps x ((Finset.mem_powersetCard.mp hq).1 hx)
        rw [selector_extensions_weight V R q f (Finset.mem_powersetCard.mp hq).1 inj qmaps]
        simp [inj]
      · rw [selector_extensions_empty V R q f inj]
        simp [inj]

theorem observed_sum_le (V R : Finset Nat) (f : Nat → Nat) (maps : ∀ x ∈ V, f x ∈ R)
    (Q : Table) (T : Tree) :
    (∑ W ∈ transversals V f R, observedCost V f Q T W) ≤
      (transversals V f R).card * score V Q T := by
  classical
  rw [observed_sum V R f maps Q T]
  apply Nat.mul_le_mul_left
  unfold score
  apply Finset.sum_le_sum
  intro q hq
  by_cases inj : Set.InjOn f q <;> simp [inj,quartetError]

theorem reps_nonempty (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (hne : V.Nonempty) : (groups.image rep).Nonempty := by
  obtain ⟨x,hx⟩ := hne
  exact ⟨project groups x,project_in_reps V Q groups good x hx⟩

theorem reps_selector (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) : groups.image rep ∈ transversals V (project groups) (groups.image rep) := by
  classical
  have fixed (r : Nat) (hr : r ∈ groups.image rep) : project groups r = r := by
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hr
    exact project_fixed V Q groups good g hg
  apply (mem_transversals V (project groups) (groups.image rep) (groups.image rep)).mpr
  refine ⟨?_,?_,?_⟩
  · intro r hr
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hr
    exact partition_group_subset V Q groups good g hg (rep_mem g (good.2.1 g hg).1)
  · ext r
    constructor
    · intro hr
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
      simpa only [fixed x hx] using hx
    · intro hr
      exact Finset.mem_image.mpr ⟨r,hr,fixed r hr⟩
  · intro r hr s hs heq
    rwa [fixed r hr,fixed s hs] at heq

theorem weighted_optimum_le_score (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (hne : V.Nonempty) (wf : wellFormed V Q) (good : partition V Q groups)
    (T : Tree) (validT : valid V T) : optimum (groups.image rep) Q (mass groups) ≤ score V Q T := by
  classical
  let A := transversals V (project groups) (groups.image rep)
  have pos : 0 < A.card := Finset.card_pos.mpr ⟨groups.image rep,reps_selector V Q groups good⟩
  have lower : A.card * optimum (groups.image rep) Q (mass groups) ≤
      ∑ W ∈ A, observedCost V (project groups) Q T W := by
    calc
      _ = ∑ _ ∈ A, optimum (groups.image rep) Q (mass groups) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun W hW =>
        selector_cost_lower V Q groups wf good T validT W hW (reps_nonempty V Q groups good hne))
  exact Nat.le_of_mul_le_mul_left
    (lower.trans (observed_sum_le V (groups.image rep) (project groups)
      (project_in_reps V Q groups good) Q T)) pos

end PendantKernel
