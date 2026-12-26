module
public import WernQuartets.Classification
public import WernQuartets.SelectorDefs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

namespace Selector

variable {n s : ℕ} {S : Scaffold n s} {F : Family S}
    {a b c d x y : Fin n} {Q : Profile n}

lemma diff (h : conflict Q a b c d) : Apart a b c d := by
  rcases h with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
  · exact resolve_apart h
  · exact resolve_apart h
  have := resolve_apart h
  unfold Apart at *
  grind

lemma loc (S : Scaffold n s) (F : Family S) (i : Fin S.count)
    (h : Apart (via S i a) (via S i b) (via S i c) (via S i d)) :
    resolve (spliced S F) a b c d ↔ resolve (F i) (via S i a) (via S i b)
      (via S i c) (via S i d) :=
  (read_splice S F (apart_pull _ h)).trans (read_center S F i h)

lemma conf (S : Scaffold n s) (F : Family S) (i : Fin S.count)
    (h : Apart (via S i a) (via S i b) (via S i c) (via S i d)) :
    conflict (spliced S F) a b c d ↔
    conflict (F i) (via S i a) (via S i b) (via S i c) (via S i d) := by
  have h' : Apart (via S i a) (via S i c) (via S i b) (via S i d) := by
    unfold Apart at *; grind
  have h'' : Apart (via S i a) (via S i d) (via S i b) (via S i c) := by
    unfold Apart at *; grind
  simp only [conflict,loc S F i h,loc S F i h',loc S F i h'']

lemma center (h : conflict (spliced S F) a b c d) :
    ∃ i, Apart (via S i a) (via S i b) (via S i c) (via S i d) := by
  have ap := diff h
  have h' : Apart a c b d := by unfold Apart at *; grind
  have h'' : Apart a d b c := by unfold Apart at *; grind
  simp only [conflict,read_splice S F ap,read_splice S F h',read_splice S F h'',
    fill] at h
  by_contra miss
  have exclude {i} {u v r t : Fin (S.size i)} (e : resolve (F i) u v r t) :
      Apart u v r t := resolve_apart e
  rcases h with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · rcases p with p|⟨i,p⟩
    · rcases q with q|⟨i,q⟩
      · exact display_thin _ ap p q
      · exact miss ⟨i,by have := exclude q; unfold Apart at *; grind⟩
    · exact miss ⟨i,exclude p⟩
  · rcases p with p|⟨i,p⟩
    · rcases q with q|⟨i,q⟩
      · exact display_thin _ (by unfold Apart at *; grind) p.swap.flip.swap q
      · exact miss ⟨i,by have := exclude q; unfold Apart at *; grind⟩
    · exact miss ⟨i,exclude p⟩
  · rcases p with p|⟨i,p⟩
    · rcases q with q|⟨i,q⟩
      · exact display_thin _ (by unfold Apart at *; grind) p.swap.flip.swap q.swap.flip.swap
      · exact miss ⟨i,by have := exclude q; unfold Apart at *; grind⟩
    · exact miss ⟨i,by have := exclude p; unfold Apart at *; grind⟩

lemma at_center (i : Fin S.count) (h : conflict (spliced S F) a b c d)
    (ab : via S i a ≠ via S i b) (ac : via S i a ≠ via S i c)
    (bc : via S i b ≠ via S i c) :
    conflict (F i) (via S i a) (via S i b) (via S i c) (via S i d) := by
  obtain ⟨j,p⟩ := center h
  have t := (center_star S j).mpr p
  have eq := S.center.injective (junction_unique ((via_between S i _ _).mpr ab)
    ((via_between S i _ _).mpr ac) ((via_between S i _ _).mpr bc)
    t.1 t.2.1 t.2.2.2.1)
  subst j
  exact (conf S F i p).mp h

end Selector
end WernQuartets
