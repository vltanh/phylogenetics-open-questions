module
public import WernQuartets.Conflicts
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset
open scoped Classical

lemma conflict_description {n : ℕ} {a b c d : Fin n} (ap : Apart a b c d) :
    conflict (cycleSupport n) a b c d ↔ a.val < 2 ∨ b.val < 2 ∨ c.val < 2 ∨ d.val < 2 :=
  (LocalSelect.clash_iff ap).trans (LocalSelect.has_bottom ap)

namespace LocalSelect
variable {n : ℕ} {a b c d x y i j k l : Fin n}

lemma apart_conflict {Q : Profile n} (hc : conflict Q a b c d) : Apart a b c d := by
  have apt {u v w z : Fin n} (e : resolve Q u v w z) : Apart u v w z := by
    obtain ⟨q,_,rfl,rfl,rfl,rfl⟩ := e
    exact apart_quartet q
  rcases hc with h | h | h
  · exact apt h.1
  · exact apt h.1
  · have := apt h.1
    grind [Apart]

lemma panel_info (hp : panel (cycleSupport n) x y i j k l) :
    x ≠ y ∧ x.val < 2 ∧ y.val < 2 ∧ 2 ≤ i.val ∧ 2 ≤ j.val ∧ 2 ≤ k.val ∧ 2 ≤ l.val := by
  obtain ⟨a,b,c,d,_,f,g⟩ := hp
  have ap := apart_conflict a
  have bp := apart_conflict b
  have dp := apart_conflict d
  have fp := apart_conflict f
  have gp : Apart i j k l := by grind [Apart]
  rw [conflict_description gp] at g
  rw [conflict_description bp] at b
  rw [conflict_description (apart_conflict c)] at c
  exact ⟨ap.1,by omega⟩

lemma panel_of (ne : x ≠ y) (hx : x.val < 2) (hy : y.val < 2)
    (ap : Apart i j k l) (hi : 2 ≤ i.val) (hj : 2 ≤ j.val)
    (hk : 2 ≤ k.val) (hl : 2 ≤ l.val) : panel (cycleSupport n) x y i j k l := by
  unfold Apart at ap
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [conflict_description (by unfold Apart; omega)]
  all_goals omega

private lemma tests (ne : x ≠ y) (hx : x.val < 2) (hy : y.val < 2)
    (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) (hk : 2 ≤ k.val) :
    form geneticRank x i j k ↔ form geneticRank x i y j ∧ form geneticRank x i y k := by
  simp only [form,geneticRank,max_lt_iff,lt_min_iff,
    show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show j.val ≠ 0 by omega,
    show j.val ≠ 1 by omega, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega, ite_false]
  split_ifs <;> omega

private def pick (a b c d : Fin n) : Prop :=
  ∃ x y i j k l : Fin n, panel (cycleSupport n) x y i j k l ∧
    (parallelPairs a b c d x i y j ∨ (parallelPairs a b c d x i j k ∧
     resolve (cycleSupport n) x i y j ∧ resolve (cycleSupport n) x i y k))

private lemma chosen (e : source a b c d) (w : pick a b c d) : form geneticRank a b c d := by
  obtain ⟨x,y,i,j,k,l,hp,p⟩ := w
  obtain ⟨ne,hx,hy,hi,hj,hk,_⟩ := panel_info hp
  rcases p with par | ⟨par,pj,pk⟩
  · exact form_parallel par (opposite hx hy hi hj (source_parallel par e))
  · have aj := apart_conflict hp.1
    have ak := apart_conflict hp.2.1
    have bk := apart_conflict hp.2.2.1
    rw [resolve_source (by grind [Apart])] at pj pk
    exact form_parallel par ((tests ne hx hy hi hj hk).mpr
      ⟨opposite hx hy hi hj pj, opposite hx hy hi hk pk⟩)

private lemma pick_flip (e : pick b a c d) : pick a b c d := by
  obtain ⟨x,y,i,j,k,l,hp,p⟩ := e
  refine ⟨x,y,i,j,k,l,hp,?_⟩
  unfold parallelPairs at *
  grind

private lemma pick_swap (e : pick c d a b) : pick a b c d := by
  obtain ⟨x,y,i,j,k,l,hp,p⟩ := e
  refine ⟨x,y,i,j,k,l,hp,?_⟩
  unfold parallelPairs at *
  grind

private lemma fresh (h : 6 ≤ n) (i j k : Fin n) :
    ∃ l : Fin n, 2 ≤ l.val ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  by_contra! bad
  have aux (m : ℕ) (hm : 2 ≤ m) (hn : m < n) :
      m = i.val ∨ m = j.val ∨ m = k.val := by
    specialize bad ⟨m,hn⟩ hm
    simp only [ne_eq, Fin.ext_iff] at bad
    tauto
  have := aux 2 (by decide) (by omega)
  have := aux 3 (by decide) (by omega)
  have := aux 4 (by decide) (by omega)
  have := aux 5 (by decide) (by omega)
  omega

private lemma pick_two (h : 6 ≤ n) (ap : Apart a b c d) (ha : a.val < 2)
    (hc : c.val < 2) : pick a b c d := by
  unfold Apart at ap
  have hb : 2 ≤ b.val := by omega
  have hd : 2 ≤ d.val := by omega
  obtain ⟨k,hk,kb,kd,_⟩ := fresh h b d d
  obtain ⟨l,hl,lb,ld,lk⟩ := fresh h b d k
  refine ⟨a,c,b,d,k,l,panel_of (by omega) ha hc (by unfold Apart; omega) hb hd hk hl,
    .inl ?_⟩
  exact .inl ⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩

private lemma pick_single (h : 6 ≤ n) (ap : Apart a b c d) (ha : a.val < 2)
    (hb : 2 ≤ b.val) (hc : 2 ≤ c.val) (hd : 2 ≤ d.val) (e : form geneticRank a b c d) :
    pick a b c d := by
  let y : Fin n := ⟨1-a.val,by omega⟩
  have hy : y.val < 2 := by simp only [y]; omega
  have ne : a ≠ y := by simp only [y,ne_eq,Fin.ext_iff]; omega
  obtain ⟨l,hl,lb,lc,ld⟩ := fresh h b c d
  unfold Apart at ap
  have pan : panel (cycleSupport n) a y b c d l :=
    panel_of ne ha hy (by unfold Apart; omega) hb hc hd hl
  obtain ⟨ec,ed⟩ := (tests ne ha hy hb hc hd).mp e
  exact ⟨a,y,b,c,d,l,pan,.inr ⟨.inl ⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩,
    (resolve_source (by unfold Apart; omega)).mpr (.inl (.inl ec)),
    (resolve_source (by unfold Apart; omega)).mpr (.inl (.inl ed))⟩⟩

private lemma pick_first (h : 6 ≤ n) (ap : Apart a b c d) (ha : a.val < 2)
    (e : form geneticRank a b c d) : pick a b c d := by
  by_cases hc : c.val < 2
  · exact pick_two h ap ha hc
  by_cases hd : d.val < 2
  · obtain ⟨x,y,i,j,k,l,hp,p⟩ := pick_two h (a := a) (b := b) (c := d) (d := c)
      (by grind [Apart]) ha hd
    refine ⟨x,y,i,j,k,l,hp,?_⟩
    unfold parallelPairs at *
    grind
  have hb : 2 ≤ b.val := by
    unfold Apart at ap
    simp only [form,geneticRank,max_lt_iff,lt_min_iff,
      show c.val ≠ 0 by omega, show c.val ≠ 1 by omega, show d.val ≠ 0 by omega,
      show d.val ≠ 1 by omega, ite_false] at e
    split_ifs at e <;> omega
  exact pick_single h ap ha hb (by omega) (by omega) e

private lemma selected (h : 6 ≤ n) (ap : Apart a b c d) (e : form geneticRank a b c d)
    (hc : conflict (cycleSupport n) a b c d) : pick a b c d := by
  rcases (conflict_description ap).mp hc with ha | hb | hc | hd
  · exact pick_first h ap ha e
  · exact pick_flip (pick_first h (by grind [Apart]) hb ((form_flip _).mp e))
  · exact pick_swap (pick_first h (by grind [Apart]) hc ((form_swap _).mp e))
  · exact pick_swap (pick_flip (pick_first h (by grind [Apart]) hd
      ((form_flip _).mp ((form_swap _).mp e))))

private lemma recover (ap : Apart a b c d) (e : source a b c d)
    (sel : ¬conflict (cycleSupport n) a b c d ∨ pick a b c d) : form geneticRank a b c d := by
  rcases sel with neg | w
  · rw [conflict_description ap] at neg
    exact (plain (by omega) (by omega) (by omega) (by omega)).mp e
  · exact chosen e w

end LocalSelect

lemma local_selector {n : ℕ} (h : 6 ≤ n) :
    selectProfile (cycleSupport n) = caterpillar geneticRank := by
  ext q
  have ap := apart_quartet q
  constructor
  · rintro ⟨e,p⟩
    exact LocalSelect.recover ap e p
  · intro e
    refine ⟨.inl (.inl e),or_iff_not_imp_left.mpr ?_⟩
    intro c
    exact LocalSelect.selected h ap e (not_not.mp c)

end WernQuartets
