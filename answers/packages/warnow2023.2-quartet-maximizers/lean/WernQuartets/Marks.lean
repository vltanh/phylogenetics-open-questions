module
public import WernQuartets.Panels
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

namespace Selector

variable {n s : ℕ} {S : Scaffold n s} {F : Family S}
    {a b c d x y : Fin n} {Q : Profile n}

def marked (Q : Profile n) (a b c d : Fin n) : Prop :=
  ∃ x y i j k l : Fin n, panel Q x y i j k l ∧
    (parallelPairs a b c d x i y j ∨ (parallelPairs a b c d x i j k ∧
     resolve Q x i y j ∧ resolve Q x i y k))

lemma resolve_select (Q : Profile n) (ap : Apart a b c d) :
    resolve (selectProfile Q) a b c d ↔
      resolve Q a b c d ∧ (¬conflict Q a b c d ∨ marked Q a b c d) := by
  rw [resolve_quad _ ap,resolve_quad Q ap]
  rfl

lemma project_mark (h : marked (spliced S F) a b c d) :
    ∃ i, Apart (via S i a) (via S i b) (via S i c) (via S i d) ∧
      marked (F i) (via S i a) (via S i b) (via S i c) (via S i d) := by
  obtain ⟨x,y,u,v,w,z,p,rule⟩ := h
  obtain ⟨i,r⟩ := project_panel p
  obtain ⟨_,xyuv,xuvw,xyuw⟩ := panel_distinct r
  rcases rule with g|⟨g,bv,bw⟩
  · have pp := pair_map (via S i) g
    refine ⟨i,pair_apart pp (by unfold Apart at *; grind),_,_,_,_,_,_,r,.inl pp⟩
  · have pp := pair_map (via S i) g
    refine ⟨i,pair_apart pp xuvw,_,_,_,_,_,_,r,.inr ⟨pp,?_,?_⟩⟩
    · exact (loc S F i (by unfold Apart at *; grind)).mp bv
    · exact (loc S F i (by unfold Apart at *; grind)).mp bw

lemma lift_mark (S : Scaffold n s) (F : Family S) (i : Fin S.count)
    (h : Apart (via S i a) (via S i b) (via S i c) (via S i d))
    (m : marked (F i) (via S i a) (via S i b) (via S i c) (via S i d)) :
    marked (spliced S F) a b c d := by
  obtain ⟨f,hf,fa,fb,fc,fd⟩ := section_for S i h
  obtain ⟨x,y,u,v,w,z,p,rule⟩ := m
  have back (u v w z : Fin (S.size i)) (h : resolve (F i) u v w z) :
      resolve (spliced S F) (f u) (f v) (f w) (f z) := by
    have r : resolve (F i) (via S i (f u)) (via S i (f v)) (via S i (f w))
        (via S i (f z)) := by simpa only [hf] using h
    exact (loc S F i (resolve_apart r)).mpr r
  refine ⟨f x,f y,f u,f v,f w,f z,lift_panel S F i (by simpa only [hf] using p),?_⟩
  rcases rule with g|⟨g,q,r⟩
  · left
    simpa only [fa,fb,fc,fd] using pair_map f g
  · exact .inr ⟨by simpa only [fa,fb,fc,fd] using pair_map f g,back _ _ _ _ q,back _ _ _ _ r⟩

lemma select_splice (S : Scaffold n s) (F G : Family S)
    (sel : ∀ i, selectProfile (F i) = G i) (co : Coherent (resolve (spliced S G))) :
    selectProfile (spliced S F) = spliced S G := by
  have sub : spliced S G ⊆ spliced S F := by
    apply splice_sub
    intro i
    rw [← sel i]
    exact fun _ h => h.1
  ext q
  have ap := apart_quartet q
  constructor
  · intro h
    have mem : q ∈ spliced S F := h.1
    have val := (resolve_mem _ _).mpr mem
    rcases h.2 with single|mark
    · rcases co.total ap with u|u|u
      · exact (resolve_mem _ _).mp u
      · exact (single (.inl ⟨val,(resolve_quad _ (resolve_apart u)).mpr
          (sub ((resolve_quad _ _).mp u))⟩)).elim
      · exact (single (.inr (.inl ⟨val,(resolve_quad _ (resolve_apart u)).mpr
          (sub ((resolve_quad _ _).mp u))⟩))).elim
    obtain ⟨i,hq,r⟩ := project_mark mark
    rw [← resolve_mem,loc S G i hq,← sel i,resolve_select _ hq]
    exact ⟨(loc S F i hq).mp val,.inr r⟩
  · intro h
    refine ⟨sub h,or_iff_not_imp_left.mpr ?_⟩
    intro e
    obtain ⟨i,hq⟩ := center (not_not.mp e)
    rw [← resolve_mem,loc S G i hq,← sel i,resolve_select _ hq] at h
    exact lift_mark S F i hq (h.2.resolve_left (not_not.mpr ((conf S F i hq).mp (not_not.mp e))))

end Selector
end WernQuartets
