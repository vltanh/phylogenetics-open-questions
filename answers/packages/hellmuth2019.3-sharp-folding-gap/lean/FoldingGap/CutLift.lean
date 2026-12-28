module

public import FoldingGap.Cut
public import FoldingGap.Side
public import FoldingGap.TwoSides

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Gene

variable {I S : Type} {T : Gene I S} {i j : I} {a b : S} [Fintype S]

variable [Fintype I]

def tint (T : Gene I S) (i : T.Core) (C : Finset S) : T.Code → Prop
  | .plant => False
  | .node j => T.under i j
  | .joint s => s.val ∈ C
  | .tip a => a ∈ C

theorem Good.tint_side (ok : T.Good) (i : T.Core) (C : Finset S) (below : C ⊆ T.colors i)
    (extra : ∀ a, a ∉ C → T.outside i a) :
    Side T.network (.node i) (T.tint i C) := by
  have consistent (a : S) : ∃ v, Arc T.network v (T.gate a) ∧ (T.tint i C v ↔ a ∈ C) := by
    by_cases h : a ∈ C
    · obtain ⟨j,p,q⟩ := ok.desc_site i.property (below h)
      exact ⟨.node j,(T.exposed _ _).mpr p,iff_of_true q h⟩
    · obtain ⟨j,p,q⟩ := (ok.outside_sites i.property).mp (extra a h)
      exact ⟨.node j,(T.exposed _ _).mpr p,iff_of_false q h⟩
  refine ⟨id,Relation.ReflTransGen.refl,?_⟩
  intro v n m
  cases v with
  | plant => exact (n rfl).elim
  | node j =>
    obtain ⟨p,e⟩ := ok.valid.has_parent n
    refine ⟨p,e,?_⟩
    rw [← T.parent,node_parents ok] at e
    rcases e with ⟨rfl,eq⟩|⟨k,rfl,h⟩
    · show False ↔ T.under i j
      refine iff_of_false id ?_
      intro path
      rcases path.cases_tail with h|⟨p,_,e⟩
      · exact m (congrArg Code.node (Subtype.ext h))
      · exact ok.noParent _ (eq ▸ e)
    · exact ⟨fun p => Relation.ReflTransGen.tail p h,fun p =>
        (ok.unstep h p).resolve_left (fun eq => m (congrArg Code.node (Subtype.ext eq.symm)))⟩
  | joint s =>
    have e := consistent s.val
    rw [gate,dite_eq_left s.property] at e
    exact e
  | tip a =>
    by_cases h : 2 ≤ T.d a
    · exact ⟨.joint ⟨a,h⟩,by simp [Arc,network,next],Iff.rfl⟩
    · have e := consistent a
      rw [gate,dite_eq_right h] at e
      exact e

theorem Good.internal_side (ok : T.Good) {i j : T.Core} {F : T.Code → Prop}
    (s : Side T.network (.node i) F) : F (.node j) ↔ T.under i j := by
  constructor
  · intro h
    have path := s.selected ok.valid.multi h
    have recovers {u v : T.Code} (p : Reach T.network u v) :
        ∀ x y, u = .node x → v = .node y → T.under x y := by
      induction p with
      | refl =>
        rintro x y rfl e
        rw [Code.node.inj e]
      | @tail k _ q a ih =>
        rintro x y rfl rfl
        rw [← T.parent,node_parents ok] at a
        rcases a with ⟨rfl,_⟩|⟨w,rfl,e⟩
        · have r := reach_rank ok.valid q
          simp [network,height] at r
        · exact (ih x w rfl rfl).tail e
    exact recovers path i j rfl rfl
  · intro path
    have follows {x y : I} (q : T.under x y) :
        ∀ (a : T.Mixed x) (b : T.Mixed y), F (.node ⟨x,a⟩) → F (.node ⟨y,b⟩) := by
      induction q with
      | refl => exact fun _ _ h => h
      | tail _ e ih =>
        intro p r h
        have l := ok.up e r
        exact s.propagate ok.valid.multi ((T.internal ⟨_,l⟩ _).mpr e)
          (ok.valid.separate ((ok.tree_iff _).mpr ⟨_,rfl⟩)) (ih p l h)
    exact follows path i.property j.property s.start

theorem Good.leaf_side (ok : T.Good) {i : T.Core} {F : T.Code → Prop}
    (s : Side T.network (.node i) F) (a : S) :
    ∃ j : T.Core, T.port j a ∧ (F (.tip a) ↔ T.under i j) := by
  have gate_side : F (T.gate a) ↔ F (.tip a) := by
    rw [gate]
    split
    · exact s.uniform ok.valid.multi (by simp [Arc,network,next]) (ok.valid.leaf_not_hybrid a)
        (by simp)
    · exact Iff.rfl
  have ne : T.gate a ≠ T.network.root := by
    unfold gate
    split <;> simp [network]
  obtain ⟨p,e,h⟩ := s.select _ ne (T.not_node a i)
  rw [← T.parent,end_entry ok] at e
  obtain ⟨j,rfl,q⟩ := e
  exact ⟨j,q,(h.trans gate_side).symm.trans (ok.internal_side s)⟩


end Gene

end FoldingGap
