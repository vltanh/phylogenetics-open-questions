module
public import LevelTwoWern.Cases
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset

namespace Classify

private def catalogue : List Options :=
  [⟨0,2,4,3⟩, ⟨0,2,6,3⟩, ⟨0,4,2,5⟩,
   ⟨0,4,6,5⟩, ⟨0,6,2,7⟩, ⟨0,6,4,7⟩,
   ⟨1,3,5,2⟩, ⟨1,3,7,2⟩, ⟨1,5,3,4⟩,
   ⟨1,5,7,4⟩, ⟨1,7,3,6⟩, ⟨1,7,5,6⟩,
   ⟨2,3,0,1⟩, ⟨4,5,0,1⟩, ⟨6,7,0,1⟩]

private def rev (o : Options) : Options := ⟨o.y,o.x,o.v,o.u⟩

set_option synthInstance.maxSize 1024 in
private lemma choose (o : Options) (ho : o.Valid) :
    ∃ a ∈ catalogue, a = o ∨ a = rev o := by
  have test : ∀ x : Fin 8, ∀ y ∈ template x, ∀ u ∈ template x, u ≠ y →
      ∀ v ∈ template y, v ≠ x →
        Options.mk x y u v ∈ catalogue ∨ Options.mk y x v u ∈ catalogue := by
    decide +kernel
  rcases ho with ⟨hy,hu,ne,hv,nx⟩
  rcases test o.x o.y hy o.u hu ne o.v hv nx with h|h
  · exact ⟨o,h,.inl rfl⟩
  · exact ⟨rev o,h,.inr rfl⟩

private def arm (e : Pair8) : ℕ := (max e.1 e.2).val / 2

private def slice (e d : Pair8) (i : Fin 8) : Bool :=
  if min e.1 e.2 < 2 ∧ min d.1 d.2 < 2 then
    decide (i = max e.1 e.2 ∨ i = max d.1 d.2)
  else decide ((i = e.1 ∨ i = e.2) ∧ (i = d.1 ∨ i = d.2))

private def point (e d : Pair8) : Fin 8 :=
  if min e.1 e.2 < 2 then max e.1 e.2 else max d.1 d.2

private lemma separate (e d : Pair8) (he : e.2 ∈ template e.1) (hd : d.2 ∈ template d.1)
    (h : Spans e d) : arm e ≠ arm d ∨ samePair e d := by
  have cuts : ∀ x : Fin 8, ∀ y ∈ template x, ∀ u : Fin 8, ∀ v ∈ template u,
      arm (x,y) = arm (u,v) → ¬samePair (x,y) (u,v) →
      slice (x,y) (u,v) 0 ≠ slice (x,y) (u,v) (point (x,y) (u,v)) ∧
      ∀ i : Fin 8, ∀ j ∈ template i, slice (x,y) (u,v) i ≠ slice (x,y) (u,v) j →
        samePair (i,j) (x,y) ∨ samePair (i,j) (u,v) := by
    unfold samePair
    decide +kernel
  by_contra! bad
  obtain ⟨diff,agree⟩ := cuts e.1 e.2 he d.1 d.2 hd bad.1 bad.2
  apply diff
  apply h
  rintro i j ⟨edge,a,b⟩
  by_contra ne
  exact (agree i j edge ne).elim a b

private def drops (o : Options) : List Pair8 :=
  [o.drop .zero,o.drop .forward,o.drop .backward]

set_option synthInstance.maxSize 1024 in
private lemma allowed (a b : Options) (ha : a ∈ catalogue) (hb : b ∈ catalogue)
    (d : disjointOptions a b) (connected : ∀ t u, Spans (a.drop t) (b.drop u)) :
    (a,b) ∈ casesList ∨ (b,a) ∈ casesList := by
  have test : ∀ o ∈ catalogue, ∀ p ∈ catalogue, disjointOptions o p →
      (∀ e ∈ drops o, ∀ f ∈ drops p, arm e ≠ arm f ∨ samePair e f) →
      (o,p) ∈ casesList ∨ (p,o) ∈ casesList := by
    unfold disjointOptions samePair
    decide +kernel
  have edges : ∀ o ∈ catalogue, ∀ e ∈ drops o, e.2 ∈ template e.1 := by decide +kernel
  have witness (o : Options) (e : Pair8) (he : e ∈ drops o) : ∃ t, e = o.drop t := by
    simp only [drops, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl
    · exact ⟨.zero,rfl⟩
    · exact ⟨.forward,rfl⟩
    · exact ⟨.backward,rfl⟩
  apply test a ha b hb d
  intro e he f hf
  apply separate e f (edges a ha e he) (edges b hb f hf)
  obtain ⟨t,rfl⟩ := witness a e he
  obtain ⟨u,rfl⟩ := witness b f hf
  exact connected t u

private lemma either_rev {o a : Options} (h : a = o ∨ a = rev o) : o = a ∨ o = rev a := by
  rcases h with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl

private lemma match_drop {o a : Options} (h : a = o ∨ a = rev o) (t : Transfer) :
    ∃ u, ∀ e, samePair e (o.drop t) ↔ samePair e (a.drop u) := by
  rcases h with rfl|rfl
  · exact ⟨t,fun _ => Iff.rfl⟩
  cases t with
  | zero => exact ⟨.zero, fun _ => or_comm⟩
  | forward => exact ⟨.backward,fun _ => Iff.rfl⟩
  | backward => exact ⟨.forward,fun _ => Iff.rfl⟩

private lemma match_shows {o p a b : Options} (ha : a = o ∨ a = rev o) (hb : b = p ∨ b = rev p)
    {i j k l : Fin 6} (h : Shows o p i j k l) : Shows a b i j k l := by
  obtain ⟨t,u,f,hi,hj,hk,hl,cross⟩ := h
  obtain ⟨t',ht⟩ := match_drop ha t
  obtain ⟨u',hu⟩ := match_drop hb u
  refine ⟨t',u',f,hi,hj,hk,hl,?_⟩
  simpa only [CrossOnce,afterDrop,ht,hu] using cross

private lemma swap_shows {a b : Options} {i j k l : Fin 6}
    (h : Shows a b i j k l) : Shows b a i j k l := by
  obtain ⟨t,u,f,hi,hj,hk,hl,cross⟩ := h
  refine ⟨u,t,f,hi,hj,hk,hl,?_⟩
  intro x y z w p q
  exact cross x y z w ⟨p.1,p.2.2,p.2.1⟩ ⟨q.1,q.2.2,q.2.1⟩

end Classify

open Classify in
theorem options_normal (o p : Options) (ho : o.Valid) (hp : p.Valid) (d : disjointOptions o p)
    (connected : ∀ t u, Spans (o.drop t) (p.drop u)) :
    ∃ a b, (a,b) ∈ casesList ∧ ∀ i j k l, Shows o p i j k l ↔ Shows a b i j k l := by
  obtain ⟨a,ha,ra⟩ := choose o ho
  obtain ⟨b,hb,rb⟩ := choose p hp
  have disj : disjointOptions a b := by
    rcases ra with rfl|rfl <;> rcases rb with rfl|rfl <;>
      simp only [disjointOptions,rev] at d ⊢ <;> tauto
  have spans (t u : Transfer) : Spans (a.drop t) (b.drop u) := by
    obtain ⟨t',ht⟩ := match_drop (either_rev ra) t
    obtain ⟨u',hu⟩ := match_drop (either_rev rb) u
    simpa only [Spans,afterDrop,ht,hu] using connected t' u'
  have eq (i j k l : Fin 6) : Shows o p i j k l ↔ Shows a b i j k l :=
    ⟨match_shows ra rb, match_shows (either_rev ra) (either_rev rb)⟩
  rcases allowed a b ha hb disj spans with h|h
  · exact ⟨a,b,h,eq⟩
  · exact ⟨b,a,h,fun i j k l => (eq i j k l).trans ⟨swap_shows,swap_shows⟩⟩

end LevelTwoWern
