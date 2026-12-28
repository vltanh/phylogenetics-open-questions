module
public import QuartetApprox.CrownGroups
@[expose] public section
namespace QuartetApprox

theorem install_tip_plug (U : Finset Nat → Tree (Option Nat)) (x : Nat) :
    install U (.tip x)=plug (U {x}) (.tip x) := by
  unfold install plug
  apply congrArg (fun f => substitute f (U {x}))
  funext o
  cases o <;> rfl

theorem install_fork_plug (U : Finset Nat → Tree (Option Nat)) (L R : Tree Nat) :
    install U (.fork L R)=plug (U (clade (.fork L R))) (.fork (install U L) (install U R)) := by
  rw [install]
  unfold plug
  apply congrArg (fun f => substitute f (U (clade (.fork L R))))
  funext o
  cases o <;> rfl

/-- The comparator itself factors through its actual pruned backbone, with
one marker and exactly its true attachment-group leaves at every edge. -/
theorem backbone_decorations (A : Finset Nat) (t B : Tree Nat)
    (unique : (labels t).Nodup) (hp : prune (fun x => decide (x∈A)) t=some B) :
    ∃ U : Finset Nat → Tree (Option Nat),
      (∀ e∈edgeNames B, (labels (U e)).Perm
        (none::((attachmentGroup A t e).toList.map some))) ∧ install U B=t := by
  induction B generalizing t with
  | tip x =>
    have hc := crown_restriction A t (.tip x) hp
    have rootEq : A∩clade t={x} := (clade_of_prune A t (.tip x) hp).symm
    have anchored : (A∩clade t).Nonempty := by rw [rootEq]; simp
    refine ⟨fun _ => crownContext A t,?_,?_⟩
    · intro e he
      have heq : e={x} := by simpa [edgeNames] using he
      subst e
      simpa only [rootEq] using crownContext_group_labels A t unique anchored
    · rw [install_tip_plug]
      rw [← hc]
      exact crownContext_plug A t
  | fork L R hL hR =>
    obtain ⟨l,r,hc,hpl,hpr⟩ := crown_restriction A t (.fork L R) hp
    have hunique : (labels (.fork l r)).Nodup := hc ▸ crown_nodup A t unique
    obtain ⟨UL,labelsL,installL⟩ := hL l hunique.of_append_left hpl
    obtain ⟨UR,labelsR,installR⟩ := hR r hunique.of_append_right hpr
    have hBnd := prune_nodup _ t (.fork L R) unique hp
    have hnames := List.nodup_cons.mp (edgeNames_nodup (.fork L R) hBnd)
    have hapart := List.disjoint_of_nodup_append hnames.2
    have notRootL (e : Finset Nat) (he : e∈edgeNames L) : e≠clade (.fork L R) := by
      intro h
      exact hnames.1 (h ▸ List.mem_append_left (edgeNames R) he)
    have notRootR (e : Finset Nat) (he : e∈edgeNames R) : e≠clade (.fork L R) := by
      intro h
      exact hnames.1 (h ▸ List.mem_append_right (edgeNames L) he)
    have rootEq : A∩clade t=clade (.fork L R) := (clade_of_prune A t _ hp).symm
    have crownEq : A∩clade (.fork l r)=clade (.fork L R) := by
      rw [← hc,crown_anchors,rootEq]
    have anchored : (A∩clade t).Nonempty := by rw [rootEq]; exact clade_nonempty _
    have groupL (e : Finset Nat) (he : e∈edgeNames L) :
        attachmentGroup A t e=attachmentGroup A l e := by
      rw [group_crown_nonroot A t unique anchored e (by rw [rootEq]; exact notRootL e he),hc]
      exact group_child_left_eq A l r L hunique hpl e he (by rw [crownEq]; exact notRootL e he)
    have groupR (e : Finset Nat) (he : e∈edgeNames R) :
        attachmentGroup A t e=attachmentGroup A r e := by
      rw [group_crown_nonroot A t unique anchored e (by rw [rootEq]; exact notRootR e he),hc]
      exact group_child_right_eq A l r R hunique hpr e he (by rw [crownEq]; exact notRootR e he)
    let U : Finset Nat → Tree (Option Nat) := fun e =>
      if e=clade (.fork L R) then crownContext A t else if e∈edgeNames L then UL e else UR e
    have Uleft (e : Finset Nat) (he : e∈edgeNames L) : U e=UL e := by
      simp only [U,ite_eq_right (notRootL e he),ite_eq_left he]
    have Uright (e : Finset Nat) (he : e∈edgeNames R) : U e=UR e := by
      have hnot : e∉edgeNames L := fun h => (List.disjoint_iff_ne.mp hapart e h e he) rfl
      simp only [U,ite_eq_right (notRootR e he),ite_eq_right hnot]
    refine ⟨U,?_,?_⟩
    · intro e he
      rcases List.mem_cons.mp he with hroot | hchild
      · subst e
        simp only [U,ite_true]
        simpa only [rootEq] using crownContext_group_labels A t unique anchored
      · rcases List.mem_append.mp hchild with hel | her
        · rw [Uleft e hel,groupL e hel]
          exact labelsL e hel
        · rw [Uright e her,groupR e her]
          exact labelsR e her
    · have hleft : install U L=l := (install_congr L U UL Uleft).trans installL
      have hright : install U R=r := (install_congr R U UR Uright).trans installR
      rw [install_fork_plug]
      rw [show U (clade (.fork L R))=crownContext A t by simp [U],hleft,hright,← hc]
      exact crownContext_plug A t

end QuartetApprox
