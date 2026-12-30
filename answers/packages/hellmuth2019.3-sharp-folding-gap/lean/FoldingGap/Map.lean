module

public import FoldingGap.Network
public import FoldingGap.Event

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Gene

variable {I S : Type} {T : Gene I S} {i j : I} {a b : S} [Fintype S]

variable [Fintype I]

def Good.image (ok : T.Good) (i : I) : T.Code :=
  if h : T.Mixed i then .node ⟨i,h⟩ else .tip (Classical.choose (ok.single h))

def Good.above (ok : T.Good) (i : I) : T.Code :=
  (T.network.parents (ok.image i)).headD .plant

def Good.place (ok : T.Good) : Placement I T.Code where
  head := ok.image
  tail := fun i => if T.spec i then ok.image i else ok.above i

theorem Good.image_live (ok : T.Good) (h : T.Mixed i) : ok.image i = .node ⟨i,h⟩ := by
  simp [image,h]

theorem Good.image_pure (ok : T.Good) (h : T.colors i = {a}) : ok.image i = .tip a := by
  unfold image
  rw [dite_eq_right (single_pure h)]
  have eq := Classical.choose_spec (ok.single (single_pure h))
  exact congrArg _ (singleton_inj.mp (eq.symm.trans h))

theorem Good.parents_image (ok : T.Good) (i : I) :
    T.network.parents (ok.image i) = [ok.above i] := by
  have h : (T.network.parents (ok.image i)).length = 1 := by
    unfold image
    split
    · exact node_single ok _
    · exact tip_single ok _
  obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp h
  rw [above,hp]
  rfl

theorem Good.precedes_entry (ok : T.Good) {u : T.Code}
    (h : Reach T.network u (ok.image i)) (ne : u ≠ ok.image i) :
    Reach T.network u (ok.above i) := by
  cases h with
  | refl => exact (ne rfl).elim
  | @tail v _ p e =>
    rw [← Gene.parent,ok.parents_image,List.mem_singleton] at e
    rwa [← e]

theorem Good.location (ok : T.Good) (i : I) :
    if T.spec i then ok.place.tail i = ok.place.head i
    else Arc T.network (ok.place.tail i) (ok.place.head i) := by
  split
  · rename_i sp; simp [place,sp]
  · rename_i no; simp [place,no,← Gene.parent,ok.parents_image]

theorem Good.bud_path (ok : T.Good) (e : a ∈ T.buds i) (live : T.Mixed i) :
    Reach T.network (ok.image i) (.tip a) ∧ ok.image i ≠ .tip a := by
  rw [ok.image_live live]
  exact ⟨(T.terminal_path _).head ((T.exposed _ _).mpr (.inl e)),by simp⟩

theorem Good.internal_path (ok : T.Good) (e : j ∈ T.branch i) (live : T.Mixed i) :
    Reach T.network (ok.image i) (ok.image j) ∧ ok.image i ≠ ok.image j := by
  rw [ok.image_live live]
  by_cases hj : T.Mixed j
  · rw [ok.image_live hj]
    have edge := (T.internal ⟨i,live⟩ ⟨j,hj⟩).mpr e
    exact ⟨.single edge,fun eq => (ok.valid.increases _ _ edge).ne (congrArg _ eq)⟩
  · obtain ⟨s,hs⟩ := ok.single hj
    rw [ok.image_pure hs]
    exact ⟨(T.terminal_path _).head ((T.exposed _ _).mpr (.inr ⟨j,e,hs⟩)),by simp⟩

theorem Good.adjacent (ok : T.Good) (well : T.well) (e : j ∈ T.branch i) :
    Ordered T T.network ok.place i j := by
  by_cases live : T.Mixed i
  · obtain ⟨p,h⟩ := ok.internal_path e live
    right
    refine ⟨?_,fun _ _ => h⟩
    simp only [place]
    split
    · exact p
    · exact ok.precedes_entry p h
  obtain ⟨s,hs⟩ := ok.single live
  have same := (ok.image_pure hs).trans (ok.image_pure (ok.pure_child hs e)).symm
  have di : ¬ T.spec i := fun h => live (ok.at_speciation well h)
  have dj : ¬ T.spec j := fun h => live (ok.up e (ok.at_speciation well h))
  exact .inl ⟨di,dj,same,by simp [place,di,dj,above,same]⟩

def Points (T : Gene I S) (u : T.Code) (X : Finset S) :=
  (∃ i : T.Core, u = .node i ∧ X = T.colors i) ∨ ∃ a, u = T.gate a ∧ X = {a}

omit [Fintype S] in
theorem points_unique {u : T.Code} {X Y : Finset S} (x : T.Points u X) (y : T.Points u Y) :
    X = Y := by
  rcases x with ⟨i,rfl,rfl⟩|⟨a,rfl,rfl⟩ <;>
    rcases y with ⟨j,h,rfl⟩|⟨b,h,rfl⟩
  · rw [Code.node.inj h]
  · exact (not_node T _ _ h.symm).elim
  · exact (not_node T _ _ h).elim
  · rw [gate_injective T h]

theorem Good.route (ok : T.Good) (live : T.Mixed i) {X : Finset S} (p : T.childColor i X) :
    ∃ x y, imageOfChild T T.network ok.place i x ∧ Arc T.network (ok.image i) y ∧
      Reach T.network y x ∧ T.Points y X := by
  rw [ok.image_live live]
  rcases p with ⟨a,e,rfl⟩|⟨j,e,rfl⟩
  · exact ⟨_,_,.inl ⟨a,e,rfl⟩,(T.exposed _ a).mpr (.inl e),T.terminal_path a,.inr ⟨a,rfl,rfl⟩⟩
  by_cases h : T.Mixed j
  · refine ⟨ok.image j,.node ⟨j,h⟩,.inr ⟨j,e,rfl⟩,(T.internal _ _).mpr e,?_,
      .inl ⟨⟨j,h⟩,rfl,rfl⟩⟩
    rw [ok.image_live h]
  · obtain ⟨b,eq⟩ := ok.single h
    refine ⟨ok.image j,T.gate b,.inr ⟨j,e,rfl⟩,(T.exposed _ b).mpr (.inr ⟨j,e,eq⟩),?_,
      .inr ⟨b,rfl,eq⟩⟩
    rw [ok.image_pure eq]
    exact T.terminal_path b

theorem Good.reconciles (ok : T.Good) (well : T.well) : Reconciles T T.network := by
  refine ⟨ok.place,ok.location,?_,fun _ _ e => ok.adjacent well e,?_⟩
  · intro i sp
    have live := ok.at_speciation well sp
    obtain ⟨X,Y,hx,hy,ne⟩ := well i sp
    obtain ⟨x,u,px,e,p,q⟩ := ok.route live hx
    obtain ⟨y,v,py,f,r,s⟩ := ok.route live hy
    have diff : u ≠ v := by rintro rfl;exact ne (points_unique q s)
    exact ⟨x,y,px,py,u,v,e,f,diff,p,r⟩
  · intro i a ha
    by_cases live : T.Mixed i
    · have path := ok.bud_path ha live
      exact ⟨path.1,fun _ => path.2⟩
    obtain ⟨s,h⟩ := ok.single live
    have mem := (ok.support i a).mpr (.inl ha)
    rw [h,mem_singleton] at mem
    subst s
    refine ⟨?_,fun sp => (live (ok.at_speciation well sp)).elim⟩
    rw [show ok.place.head i = T.network.leaf a from ok.image_pure h]

end Gene

end FoldingGap
