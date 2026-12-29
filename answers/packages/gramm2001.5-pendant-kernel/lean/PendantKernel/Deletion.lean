module
public import PendantKernel.KeptReps
public import PendantKernel.RestrictionScore
@[expose] public section
namespace PendantKernel

theorem kept_relabel_capped (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (wf : wellFormed V Q) (good : partition V Q groups) (K : Nat) (pos : 0 < K)
    (keep : Finset Nat → Finset Nat)
    (sizes : ∀ g ∈ groups, keep g ⊆ g ∧ (keep g).card = min g.card K)
    (U : Tree) (validU : valid ((groups.image keep).image rep) U) :
    ∃ T, valid (groups.image rep) T ∧
      min K (score (groups.image rep) Q T (mass groups)) =
        min K (score ((groups.image keep).image rep) Q U (mass (groups.image keep))) := by
  classical
  let N := (groups.image keep).image rep
  let f := project groups
  have NinV : N ⊆ V := kept_reps_subset V Q groups good K pos keep sizes
  have inj : Set.InjOn f N := kept_reps_inj V Q groups good K pos keep sizes
  have image : N.image f = groups.image rep := kept_reps_image V Q groups good K pos keep sizes
  let T := relabel f U
  have validT : valid (groups.image rep) T := by
    have hv := relabel_valid N U validU f inj
    rwa [image] at hv
  have preserves (q : Finset Nat) (hq : q ∈ N.powersetCard 4) :
      apart T (q.image f) (Q (q.image f)) = apart U q (Q q) := by
    obtain ⟨qN,qcard⟩ := Finset.mem_powersetCard.mp hq
    have qV := qN.trans NinV
    have hqV := Finset.mem_powersetCard.mpr ⟨qV,qcard⟩
    have injq : Set.InjOn f q := fun x hx y hy hxy => inj (qN hx) (qN hy) hxy
    rw [← projected_preference V Q groups wf good T q hqV injq]
    exact apart_relabel N U f inj (by rw [validU.2]) q (Q q) qN (wf q hqV).1
  have oldScore : score (groups.image rep) Q T (mass groups) =
      ∑ q ∈ N.powersetCard 4, if apart U q (Q q) then 0 else ∏ r ∈ q, mass groups (f r) := by
    calc
      _ = ∑ S ∈ (N.image f).powersetCard 4,
          if apart T S (Q S) then 0 else ∏ r ∈ S, mass groups r := by rw [image]; rfl
      _ = ∑ q ∈ N.powersetCard 4,
          if apart T (q.image f) (Q (q.image f)) then 0 else ∏ r ∈ q.image f, mass groups r :=
        (sum_image_quartets N f inj _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [preserves q hq]
        have coeff : (∏ r ∈ q.image f, mass groups r) = ∏ r ∈ q, mass groups (f r) :=
          Finset.prod_image (fun x hx y hy hxy =>
            inj ((Finset.mem_powersetCard.mp hq).1 hx) ((Finset.mem_powersetCard.mp hq).1 hy) hxy)
        rw [coeff]
  refine ⟨T,validT,?_⟩
  rw [oldScore]
  unfold score
  apply capped_finset_sum K (N.powersetCard 4)
  intro q hq
  by_cases h : apart U q (Q q)
  · simp only [h,ite_true]
  · simp only [h,ite_false]
    apply capped_finset_product K q
    intro r hr
    rw [kept_mass_cap V Q groups wf good K pos keep sizes r ((Finset.mem_powersetCard.mp hq).1 hr)]
    simp only [← min_assoc,min_self]
    rfl

theorem deletion_capped (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (K : Nat) (pos : 0 < K) (keep : Finset Nat → Finset Nat) (hne : V.Nonempty)
    (wf : wellFormed V Q) (good : partition V Q groups)
    (sizes : ∀ g ∈ groups, keep g ⊆ g ∧ (keep g).card = min g.card K) :
    min K (optimum V Q) = min K (optimum (groups.biUnion keep) Q) := by
  classical
  let W := groups.biUnion keep
  let H := groups.image keep
  have Wsub : W ⊆ V := kept_subset V Q groups good keep (fun g hg => (sizes g hg).1)
  have Wnonempty : W.Nonempty := kept_nonempty V Q groups good hne K pos keep sizes
  have wfW : wellFormed W Q := wellFormed_mono V W Q wf Wsub
  have goodW : partition W Q H := kept_partition V Q groups wf good K pos keep sizes
  apply Nat.le_antisymm
  · obtain ⟨U,validU,costU⟩ := optimum_attained (H.image rep) Q (mass H)
      (reps_nonempty W Q H goodW Wnonempty)
    obtain ⟨T,validT,capped⟩ := kept_relabel_capped V Q groups wf good K pos keep sizes U validU
    have original : optimum V Q ≤ score (groups.image rep) Q T (mass groups) := by
      rw [quotient_exact V Q groups hne wf good]
      exact optimum_le_score (groups.image rep) Q (mass groups) T validT
    calc
      _ ≤ min K (score (groups.image rep) Q T (mass groups)) := min_le_min_left K original
      _ = min K (score (H.image rep) Q U (mass H)) := capped
      _ = min K (optimum (H.image rep) Q (mass H)) := by rw [costU]
      _ = _ := by rw [← quotient_exact W Q H Wnonempty wfW goodW]
  · exact min_le_min_left K (optimum_restriction_le V W Q wf Wsub hne Wnonempty)

end PendantKernel
