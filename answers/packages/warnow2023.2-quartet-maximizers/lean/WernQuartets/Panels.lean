module
public import WernQuartets.Project
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

namespace Selector

variable {n s : ℕ} {S : Scaffold n s} {F : Family S}
    {a b c d x y : Fin n} {Q : Profile n}

lemma panel_distinct (p : panel Q x y a b c d) :
    Apart a b c d ∧ Apart x y a b ∧ Apart x a b c ∧ Apart x y a c := by
  obtain ⟨p,q,r,t,u,v,_⟩ := p
  have := diff p
  have := diff q
  have := diff r
  have := diff t
  have := diff u
  have := diff v
  unfold Apart at *
  grind

lemma project_panel (p : panel (spliced S F) x y a b c d) :
    ∃ i, panel (F i) (via S i x) (via S i y) (via S i a) (via S i b)
      (via S i c) (via S i d) := by
  obtain ⟨p,q,r,t,u,v,m⟩ := p
  obtain ⟨i,basis⟩ := center p
  obtain ⟨xy,xa,xb,ya,yb,ab⟩ := basis
  have q' := at_center i q xa xb ab
  have r' := at_center i r ya yb ab
  have t' := at_center i t xa xb ab
  have u' := at_center i u ya yb ab
  have w := diff q'
  have v' := at_center i v xa w.2.2.1 w.2.2.2.2.1
  refine ⟨i,(conf S F i ⟨xy,xa,xb,ya,yb,ab⟩).mp p,q',r',t',u',v',?_⟩
  exact fun e => m ((conf S F i (diff e)).mpr e)

lemma lift_panel (S : Scaffold n s) (F : Family S) (i : Fin S.count)
    (p : panel (F i) (via S i x) (via S i y) (via S i a) (via S i b)
      (via S i c) (via S i d)) : panel (spliced S F) x y a b c d := by
  have h := (panel_distinct p).1
  obtain ⟨p,q,r,t,u,v,m⟩ := p
  exact ⟨(conf S F i (diff p)).mpr p,(conf S F i (diff q)).mpr q,
    (conf S F i (diff r)).mpr r,(conf S F i (diff t)).mpr t,
    (conf S F i (diff u)).mpr u,(conf S F i (diff v)).mpr v,
    fun e => m ((conf S F i h).mp e)⟩

lemma pair_map {α β : Type} (f : α → β) {a b c d w x y z : α}
    (p : parallelPairs a b c d w x y z) :
    parallelPairs (f a) (f b) (f c) (f d) (f w) (f x) (f y) (f z) := by
  unfold parallelPairs at *
  grind

lemma pair_apart {α : Type} {a b c d w x y z : α} (p : parallelPairs a b c d w x y z)
    (h : Apart w x y z) : Apart a b c d := by
  unfold parallelPairs at *
  unfold Apart at *
  grind

lemma section_for (S : Scaffold n s) (i : Fin S.count)
    (h : Apart (via S i a) (via S i b) (via S i c) (via S i d)) :
    ∃ f : Fin (S.size i) → Fin n, (∀ u, via S i (f u) = u) ∧
      f (via S i a) = a ∧ f (via S i b) = b ∧ f (via S i c) = c ∧ f (via S i d) = d := by
  let f (u : Fin (S.size i)) :=
    if u = via S i a then a else if u = via S i b then b else if u = via S i c then c
    else if u = via S i d then d else sample S i u
  unfold Apart at h
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro u
    unfold f
    split_ifs <;> first | exact via_sample _ _ _ | grind
  all_goals unfold f; split_ifs <;> grind

end Selector
end WernQuartets
