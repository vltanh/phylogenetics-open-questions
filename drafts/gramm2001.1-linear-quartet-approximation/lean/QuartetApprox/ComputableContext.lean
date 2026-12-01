module
public import QuartetApprox.IndividualRequest
@[expose] public section
namespace QuartetApprox

def sortedReference (G : Finset Nat → Finset Nat) (e : Finset Nat) : Tree (Option Nat) :=
  combLeaf none (((G e).sort (·≤·)).map some)

theorem sortedReference_labels (G : Finset Nat → Finset Nat) (e : Finset Nat) :
    (labels (sortedReference G e)).Perm (none::(G e).toList.map some) := by
  simpa only [sortedReference,labels_combLeaf] using ((Finset.sort_perm_toList (G e) (·≤·)).map some).cons none

theorem sortedReference_holes (G : Finset Nat → Finset Nat) (e : Finset Nat) :
    (labels (sortedReference G e)).count none=1 := by
  have h := (sortedReference_labels G e).count_eq none
  have hz : ((G e).toList.map some).count (none : Option Nat)=0 := List.count_eq_zero.mpr (by simp)
  simpa [hz] using h

/-- Compute the actual tree below a named backbone edge in the installed reference. -/
def edgeBelow (U : Finset Nat → Tree (Option Nat)) : Tree Nat → Finset Nat → Tree Nat
  | .tip x, _ => .tip x
  | .fork l r, e =>
    if e=clade (.fork l r) then .fork (install U l) (install U r)
    else if e∈edgeNames l then edgeBelow U l e else edgeBelow U r e

/-- Compute the exact one-hole context surrounding a named installed edge. -/
def edgeContext (U : Finset Nat → Tree (Option Nat)) : Tree Nat → Finset Nat → Tree (Option Nat)
  | .tip _, _ => .tip none
  | .fork l r, e =>
    if e=clade (.fork l r) then .tip none
    else if e∈edgeNames l then wrapContext (U (clade (.fork l r)))
      (.fork (edgeContext U l e) (liftTree (install U r)))
    else wrapContext (U (clade (.fork l r))) (.fork (liftTree (install U l)) (edgeContext U r e))

/-- Exact constructor specification: no context or lower tree is chosen
existentially by the executable request-routing algorithm. -/
theorem edge_context_spec (B : Tree Nat) (U : Finset Nat → Tree (Option Nat))
    (unique : (labels B).Nodup)
    (markers : ∀ q∈edgeNames B, (labels (U q)).count none=1)
    (e : Finset Nat) (he : e∈edgeNames B) :
    (labels (edgeContext U B e)).count none=1 ∧
      ∀ W : Tree (Option Nat), install (Function.update U e W) B=
        plug (edgeContext U B e) (plug W (edgeBelow U B e)) := by
  induction B generalizing e with
  | tip x =>
    have heq : e={x} := by simpa [edgeNames] using he
    subst e
    refine ⟨by simp [edgeContext,labels],?_⟩
    intro W
    simp only [install,Function.update_self,edgeContext,edgeBelow,plug_none]
    unfold plug
    apply congrArg (fun f => substitute f W)
    funext o
    cases o <;> rfl
  | fork l r hl hr =>
    have hndL : (labels l).Nodup := unique.of_append_left
    have hndR : (labels r).Nodup := unique.of_append_right
    have hnames := List.nodup_cons.mp (edgeNames_nodup (.fork l r) unique)
    have hapart := List.disjoint_of_nodup_append hnames.2
    have hmL : ∀ q∈edgeNames l, (labels (U q)).count none=1 :=
      fun q hq => markers q (List.mem_cons_of_mem _ (List.mem_append_left _ hq))
    have hmR : ∀ q∈edgeNames r, (labels (U q)).count none=1 :=
      fun q hq => markers q (List.mem_cons_of_mem _ (List.mem_append_right _ hq))
    by_cases hroot : e=clade (.fork l r)
    · subst e
      have hnL : clade (.fork l r)∉edgeNames l := fun h => hnames.1 (List.mem_append_left _ h)
      have hnR : clade (.fork l r)∉edgeNames r := fun h => hnames.1 (List.mem_append_right _ h)
      refine ⟨by simp [edgeContext,labels],?_⟩
      intro W
      simp only [edgeContext,edgeBelow,ite_true,plug_none,install,Function.update_self]
      rw [install_update_outside l U _ W hnL,install_update_outside r U _ W hnR]
      unfold plug
      apply congrArg (fun f => substitute f W)
      funext o
      cases o <;> rfl
    · have hchild : e∈edgeNames l++edgeNames r := by
        exact (List.mem_cons.mp he).resolve_left hroot
      rcases List.mem_append.mp hchild with hel | her
      · have hnR : e∉edgeNames r := fun h => (List.disjoint_iff_ne.mp hapart e hel e h) rfl
        obtain ⟨hholes,hlocal⟩ := hl hndL hmL e hel
        simp only [edgeContext,edgeBelow,ite_eq_right hroot,ite_eq_left hel]
        constructor
        · rw [holes_wrap,markers _ (clade_mem_edgeNames _)]
          simp [labels,List.count_append,hholes]
        · intro W
          have hqu : (Function.update U e W) (clade (.fork l r))=U (clade (.fork l r)) :=
            Function.update_of_ne (Ne.symm hroot) W U
          simp only [install,hqu]
          rw [hlocal W,install_update_outside r U e W hnR,plug_wrap,plug_fork,plug_liftTree]
          unfold plug
          apply congrArg (fun f => substitute f (U (clade (.fork l r))))
          funext o
          cases o <;> rfl
      · have hnL : e∉edgeNames l := fun h => (List.disjoint_iff_ne.mp hapart e h e her) rfl
        obtain ⟨hholes,hlocal⟩ := hr hndR hmR e her
        have hnot : e∉edgeNames l := hnL
        simp only [edgeContext,edgeBelow,ite_eq_right hroot,ite_eq_right hnot]
        constructor
        · rw [holes_wrap,markers _ (clade_mem_edgeNames _)]
          simp [labels,List.count_append,hholes]
        · intro W
          have hqu : (Function.update U e W) (clade (.fork l r))=U (clade (.fork l r)) :=
            Function.update_of_ne (Ne.symm hroot) W U
          simp only [install,hqu]
          rw [install_update_outside l U e W hnL,hlocal W,plug_wrap,plug_fork,plug_liftTree]
          unfold plug
          apply congrArg (fun f => substitute f (U (clade (.fork l r))))
          funext o
          cases o <;> rfl

end QuartetApprox
