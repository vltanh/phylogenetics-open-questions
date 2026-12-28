module
public import QuartetApprox.AnchorGroups
public import QuartetApprox.IndividualRequest
@[expose] public section
namespace QuartetApprox

/-- The actual stem context above the first anchored branching point. -/
def crownContext (A : Finset Nat) : Tree Nat → Tree (Option Nat)
  | .tip _ => .tip none
  | .fork l r =>
    if (A∩clade l).Nonempty then
      if (A∩clade r).Nonempty then .tip none
      else .fork (crownContext A l) (liftTree r)
    else if (A∩clade r).Nonempty then .fork (liftTree l) (crownContext A r)
      else .tip none

theorem crownContext_plug (A : Finset Nat) (t : Tree Nat) :
    plug (crownContext A t) (anchorCrown A t)=t := by
  induction t with
  | tip x => rfl
  | fork l r hl hr =>
    simp only [crownContext,anchorCrown]
    split <;> split <;> simp_all only [plug_none,plug_fork,plug_liftTree]

theorem crownContext_holes (A : Finset Nat) (t : Tree Nat) :
    (labels (crownContext A t)).count none=1 := by
  induction t with
  | tip x => simp [crownContext,labels]
  | fork l r hl hr =>
    simp only [crownContext]
    split <;> split <;> simp_all only [labels,List.count_cons,List.count_nil,
      beq_self_eq_true,ite_true,zero_add,List.count_append,holes_liftTree,add_zero]

theorem crownContext_count (A : Finset Nat) (t : Tree Nat) (x : Nat) :
    (labels t).count x=(labels (anchorCrown A t)).count x+(labels (crownContext A t)).count (some x) := by
  have h := count_plug (crownContext A t) (anchorCrown A t) x
  simpa only [crownContext_plug,crownContext_holes,one_mul] using h

theorem crown_nodup (A : Finset Nat) (t : Tree Nat) (unique : (labels t).Nodup) :
    (labels (anchorCrown A t)).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro x
  have h := crownContext_count A t x
  have hcount := List.nodup_iff_count_le_one.mp unique x
  omega

theorem crownContext_labels (A : Finset Nat) (t : Tree Nat) (unique : (labels t).Nodup) :
    (labels (crownContext A t)).Perm
      (none::((clade t\clade (anchorCrown A t)).toList.map some)) := by
  apply List.perm_iff_count.mpr
  intro o
  cases o with
  | none =>
    have hz : (((clade t\clade (anchorCrown A t)).toList.map some)).count (none : Option Nat)=0 :=
      List.count_eq_zero.mpr (by simp)
    simp [crownContext_holes,hz]
  | some x =>
    have h := crownContext_count A t x
    have hnd := crown_nodup A t unique
    have hRHS : (none::((clade t\clade (anchorCrown A t)).toList.map some)).count (some x)=
        if x∈clade t\clade (anchorCrown A t) then 1 else 0 := by
      simp [List.count_map_of_injective _ some (Option.some_injective Nat) x,count_finset_list]
    rw [hRHS]
    by_cases ht : x∈labels t
    · have htc : (labels t).count x=1 := List.count_eq_one_of_mem unique ht
      by_cases hc : x∈labels (anchorCrown A t)
      · have hcc : (labels (anchorCrown A t)).count x=1 := List.count_eq_one_of_mem hnd hc
        simp only [Finset.mem_sdiff,mem_clade,ht,hc,not_true_eq_false,and_false,ite_false]
        omega
      · have hcc : (labels (anchorCrown A t)).count x=0 := List.count_eq_zero.mpr hc
        simp only [Finset.mem_sdiff,mem_clade,ht,hc,not_false_eq_true,and_self,ite_true]
        omega
    · have htc : (labels t).count x=0 := List.count_eq_zero.mpr ht
      simp only [Finset.mem_sdiff,mem_clade,ht,false_and,ite_false]
      omega

theorem stem_group_exact (A : Finset Nat) (t : Tree Nat)
    (unique : (labels t).Nodup) (anchored : (A∩clade t).Nonempty) :
    attachmentGroup A t (A∩clade t)=clade t\clade (anchorCrown A t) := by
  ext x
  simp only [attachmentGroup,Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hx,hna⟩,hp⟩
    exact ⟨hx,(root_place_iff_outside_crown A t unique anchored x hx hna).mp hp⟩
  · rintro ⟨hx,hnc⟩
    have hna : x∉A := by
      intro hA
      have hc : x∈A∩clade (anchorCrown A t) := by
        rw [crown_anchors]
        exact Finset.mem_inter.mpr ⟨hA,hx⟩
      exact hnc (Finset.mem_inter.mp hc).2
    exact ⟨⟨hx,hna⟩,(root_place_iff_outside_crown A t unique anchored x hx hna).mpr hnc⟩

theorem crownContext_group_labels (A : Finset Nat) (t : Tree Nat)
    (unique : (labels t).Nodup) (anchored : (A∩clade t).Nonempty) :
    (labels (crownContext A t)).Perm
      (none::((attachmentGroup A t (A∩clade t)).toList.map some)) := by
  rw [stem_group_exact A t unique anchored]
  exact crownContext_labels A t unique

end QuartetApprox
