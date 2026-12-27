module

public import BoundaryTrees.Mimicry

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

lemma tri_signal : triLayout.signal (fun _ => triData) (halfOn (insert around tips)) =
    exampleSignal triData (insert around tips) :=
  funext fun g => ex_signal 4 triLayout rfl _ _ g

lemma tri_legal (D : Law) : triLayout.legal D (fun _ => triData) (halfOn (insert around tips)) :=
  ⟨half_channels D (insert around tips),fun _ =>
    ⟨by norm_num [triData],by norm_num [triData],half_ok D,half_ok D,fun _ => half_ok D⟩⟩

lemma tri_f : triData.f = half := by
  funext h
  change (∏ _ : Fin 1, half h) = _
  simp

lemma tri_non_tree (D : Law) : ¬singleTree 4 D (exampleSignal triData (insert around tips)) := by
  rw [← tri_signal]
  intro t
  have h := Proof.local_test triLayout D D _ _ (tri_legal D) (0 : Fin 1) t
  change localCriterion triData.f triData.A triData.B at h
  rw [tri_f] at h
  rcases h with e|⟨p,_,_,z,_,_,_,_,_,e,_⟩
  · have k := congrFun e ((1,0) : Character)
    norm_num [half,identity] at k
  norm_num [half,z] at e

lemma tri_blind {s : Finset Taxon} (v : s.Nonempty) :
    (triangleNet s v).blind lower ∧ (triangleNet s v).blind across := by
  have e (x y : Taxon) (k : triangle.samePort x y) : triangle.point x = triangle.point y :=
    point_eq.mpr k
  exact ⟨fun _ => ⟨0,by decide,2,by decide,e _ _ (by unfold Cycle.samePort;decide)⟩,
    fun _ => ⟨0,by decide,1,by decide,e _ _ (by unfold Cycle.samePort;decide)⟩⟩

lemma prune_triangle {s : Finset Taxon} (m : s.Nonempty) (v : s ∉ insert around tips) :
    (triangleNet s m).prune {s} = commonNet := by
  have e : (insert s (insert around tips) \ ({s} : Finset (Finset Taxon))) =
      insert around tips := by
    ext x
    simp only [mem_sdiff,mem_insert,mem_singleton]
    by_cases k : x = s
    · subst x
      simp_all
    simp [k]
  unfold Network.prune triangleNet commonNet
  congr 1

lemma closed_probs {X : Type} [Fintype X] [DecidableEq X] (N : Network X) (D : Law) (p : Bool) :
    N.image D false ⊆ N.image D p := by
  rintro _ ⟨c,a,u,v,rfl⟩
  refine ⟨c,a,fun i => ⟨fun j => ?_,(u i).2⟩,v,rfl⟩
  have z := (u i).1 j
  exact ⟨z.1,z.2.1,fun _ => z.2.2 rfl⟩

/-- `ex:nontree` Conflicting binary resolutions of a tree attached to an active
triangle have a new common model containing genuine non-tree distributions. -/
theorem Proof.non_tree (D : Law) (p : Bool) :
    firstNet.additional otherNet D p = commonNet.image D.boundary p ∧
    exampleSignal triData (insert around tips) ∈ firstNet.additional otherNet D p ∧
    ∀ T : Law, ¬singleTree 4 T (exampleSignal triData (insert around tips)) := by
  have i : firstNet.blind lower ∧ firstNet.blind across := tri_blind (s := lower) (by decide)
  have j : otherNet.blind lower ∧ otherNet.blind across := tri_blind (s := across) (by decide)
  have b : firstNet.additional otherNet D p = commonNet.image D.boundary p := by
    rw [Proof.new_face _ _ _ _ lower (by decide) i.1 j.1]
    have z : ∀ s ∈ ({lower} : Finset (Finset Taxon)) ∪ {across},
        firstNet.blind s ∧ otherNet.blind s := by
      simp only [mem_union,mem_singleton]
      rintro s (rfl|rfl)
      · exact ⟨i.1,j.1⟩
      exact ⟨i.2,j.2⟩
    rw [Proof.faces _ _ _ _ _ _ (by decide) (by decide) z rfl]
    rw [firstNet,otherNet,prune_triangle _ (by decide),prune_triangle _ (by decide),
      Set.inter_self]
  refine ⟨b,?_,tri_non_tree⟩
  rw [b]
  apply closed_probs
  have e : commonNet = triLayout.network := rfl
  rw [e,← Proof.translation]
  exact ⟨_,_,tri_legal _,tri_signal.symm⟩

end
end BoundaryTrees
