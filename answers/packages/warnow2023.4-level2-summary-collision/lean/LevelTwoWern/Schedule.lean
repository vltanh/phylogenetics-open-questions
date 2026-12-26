module
public import LevelTwoWern.Options
public import LevelTwoWern.Degree
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset
open scoped Classical

private lemma unique_up {N : Network} (v : Valid N) {x : ℕ}
    (hx : x ∈ N.vertices.erase N.root) :
    ∃ z, z ≠ N.root ∧ Up N x z ∧ ∀ t, t ≠ N.root → Up N x t → t = z := by
  obtain ⟨p,hp,uniq⟩ := v.2.2.2.2.2.2.1 x hx
  by_cases r : p = N.root
  · subst p
    let arcs := N.genetic.filter fun e => e.1 = N.root
    have two : arcs.card = 2 := v.2.2.2.2.2.2.2.1
    have ax : (N.root,x) ∈ arcs := mem_filter.mpr ⟨hp,rfl⟩
    have one : (arcs.erase (N.root,x)).card = 1 := by rw [card_erase_of_mem ax,two]
    obtain ⟨⟨a,z⟩,single⟩ := card_eq_one.mp one
    have mem : (a,z) ∈ arcs.erase (N.root,x) := by rw [single]; exact mem_singleton_self _
    obtain ⟨ne,edge⟩ := mem_erase.mp mem
    obtain ⟨hz,eq⟩ := mem_filter.mp edge
    change a = N.root at eq
    subst a
    refine ⟨z,(vgen v hz).2.2.symm,.inr ⟨hp,hz,fun e => ne (by rw [e])⟩,?_⟩
    intro t nt up
    rcases up with e|⟨_,e,xt⟩
    · exact (nt (uniq _ e)).elim
    · have m : (N.root,t) ∈ arcs.erase (N.root,x) :=
        mem_erase.mpr ⟨fun e => xt (congrArg Prod.snd e.symm),mem_filter.mpr ⟨e,rfl⟩⟩
      rw [single,mem_singleton] at m
      exact congrArg Prod.snd m
  · refine ⟨p,r,.inl hp,?_⟩
    rintro t _ (e|e)
    · exact uniq _ e
    · exact (r (uniq _ e.1).symm).elim

private lemma pos_live {N : Network} (F : Frame N) (i : Fin 8) :
    F.pos i ∈ N.vertices.erase N.root := (F.body _).mpr (.inl ⟨i,rfl⟩)

private lemma up_backbone {N : Network} (v : Valid N) (F : Frame N) {i j : Fin 8}
    (u : Up N (F.pos i) (F.pos j)) : BackboneAdj N (F.pos i) (F.pos j) := by
  refine ⟨pos_live F i,pos_live F j,?_⟩
  rcases u with e|⟨a,b,ne⟩
  · exact ⟨(vgen v e).2.2.symm,.inr (.inl e)⟩
  · exact ⟨ne,.inr (.inr ⟨a,b⟩)⟩

private lemma up_position {N : Network} (v : Valid N) (s : SimpleSuppression N) (F : Frame N)
    (core : ∀ x y z, ContactAdj N x y → Up N x z → z ≠ N.root → ∃ i, F.pos i = z)
    {x y : Fin 8} (e : ContactAdj N (F.pos x) (F.pos y)) :
    ∃ u, u ∈ template x ∧ u ≠ y ∧ ∀ i, Up N (F.pos x) (F.pos i) ↔ i = u := by
  obtain ⟨z,nz,up,uniq⟩ := unique_up v (pos_live F x)
  obtain ⟨u,rfl⟩ := core _ _ z e up nz
  have b := up_backbone v F up
  refine ⟨u,(F.inner x u).mp ((adj_split v _ _).mpr (.inl b)),?_,?_⟩
  · rintro rfl
    exact no_overlap v s b e
  · intro i
    exact ⟨fun a => F.pos_inj (uniq _ (mem_erase.mp (pos_live F i)).1 a),
      fun eq => eq.symm ▸ up⟩

private lemma position_of_contact {N : Network} (v : Valid N) (s : SimpleSuppression N)
    (F : Frame N)
    (core : ∀ x y z, ContactAdj N x y → Up N x z → z ≠ N.root → ∃ i, F.pos i = z)
    (c : Arc) (hc : c ∈ N.contacts) :
    ∃ o : Options, o.Valid ∧ c = (F.pos o.x,F.pos o.y) ∧
      (∀ i, Up N (F.pos o.x) (F.pos i) ↔ i = o.u) ∧
      (∀ i, Up N (F.pos o.y) (F.pos i) ↔ i = o.v) := by
  have active := v.2.2.2.1 c hc
  have contact : ContactAdj N c.1 c.2 := .inl hc
  have adj := (adj_split v _ _).mpr (.inr contact)
  obtain ⟨x,hx⟩ := ((F.body _).mp adj.1).resolve_right fun tip => active.1 ((F.tips _).mpr tip)
  obtain ⟨y,hy⟩ := ((F.body _).mp adj.2.1).resolve_right fun tip => active.2.1 ((F.tips _).mpr tip)
  rw [←hx,←hy] at contact adj
  obtain ⟨u,hu,nu,pu⟩ := up_position v s F core contact
  have rev : ContactAdj N (F.pos y) (F.pos x) := Or.symm contact
  obtain ⟨w,hw,nw,pw⟩ := up_position v s F core rev
  exact ⟨⟨x,y,u,w⟩,⟨(F.inner x y).mp adj,hu,nu,hw,nw⟩,Prod.ext hx.symm hy.symm,pu,pw⟩

private lemma transfer_active {N : Network} (F : Frame N) {c : Arc} {o : Options}
    (eq : c = (F.pos o.x,F.pos o.y)) (h : History) (i j : Fin 8) :
    (IsContactArc c h (F.pos i) (F.pos j) ∨ IsContactArc c h (F.pos j) (F.pos i)) ↔
      samePair (i,j) (o.x,o.y) ∧ h c ≠ .zero := by
  subst c
  unfold IsContactArc
  cases h (F.pos o.x,F.pos o.y) <;> simp [samePair,F.pos_inj.eq_iff] <;> tauto

private lemma transfer_drop {N : Network} (F : Frame N) {c : Arc} {o : Options}
    (eq : c = (F.pos o.x,F.pos o.y))
    (ux : ∀ i, Up N (F.pos o.x) (F.pos i) ↔ i = o.u)
    (uy : ∀ i, Up N (F.pos o.y) (F.pos i) ↔ i = o.v)
    (h : History) (i j : Fin 8) :
    samePair (i,j) (o.drop (h c)) ↔
      (samePair (i,j) (o.x,o.y) ∧ h c = .zero) ∨
      (Up N (F.pos i) (F.pos j) ∧ Receives c h (F.pos i)) ∨
      (Up N (F.pos j) (F.pos i) ∧ Receives c h (F.pos j)) := by
  have pick (a b r t : Fin 8) (spec : ∀ i, Up N (F.pos r) (F.pos i) ↔ i = t) :
      Up N (F.pos a) (F.pos b) ∧ a = r ↔ a = r ∧ b = t := by
    by_cases ha : a = r
    · subst a
      simp [spec]
    · simp [ha]
  subst c
  unfold Receives
  cases h (F.pos o.x,F.pos o.y) <;>
    simp [Options.drop,samePair,F.pos_inj.eq_iff,fun a b => pick a b _ _ ux,
      fun a b => pick a b _ _ uy] <;> tauto

private lemma no_drops (x y a b c d : Prop) :
    (¬(x ∧ (a ∨ b)) ∧ ¬(y ∧ (c ∨ d))) ↔
    (¬((x ∧ a) ∨ (y ∧ c)) ∧ ¬((x ∧ b) ∨ (y ∧ d))) := by
  grind only

private lemma no_backbone (x y a b : Prop) (uniq : ¬(x ∧ y)) :
    (x ∧ ¬a ∨ y ∧ ¬b) ↔ (x ∨ y) ∧ ¬(x ∧ a) ∧ ¬(y ∧ b) := by
  grind only

theorem six_schedule (N : Network) (v : Valid N) (s : SimpleSuppression N) (F : Frame N)
    (c : N.contacts.card = 2)
    (core : ∀ x y z, ContactAdj N x y → Up N x z → z ≠ N.root → ∃ i, F.pos i = z) :
    ∃ o p, Schedule F o p := by
  obtain ⟨e,d,ne,contacts⟩ := card_eq_two.mp c
  have he : e ∈ N.contacts := by simp [contacts]
  have hd : d ∈ N.contacts := by simp [contacts]
  obtain ⟨o,vo,eo,ou,ov⟩ := position_of_contact v s F core e he
  obtain ⟨p,vp,dp,pu,pv⟩ := position_of_contact v s F core d hd
  have apart : disjointOptions o p := by
    have avoid := v.2.2.2.2.1 e he d hd ne
    rw [eo,dp] at avoid
    unfold disjointOptions
    exact ⟨fun h => avoid ⟨_,.inl rfl,.inl (congrArg F.pos h.symm)⟩,
      fun h => avoid ⟨_,.inl rfl,.inr (congrArg F.pos h.symm)⟩,
      fun h => avoid ⟨_,.inr rfl,.inl (congrArg F.pos h.symm)⟩,
      fun h => avoid ⟨_,.inr rfl,.inr (congrArg F.pos h.symm)⟩⟩
  have spec (h : History) (i j : Fin 8) :
      Live N h (F.pos i) (F.pos j) ↔ afterDrop (o.drop (h e)) (p.drop (h d)) i j := by
    have ct : ContactAdj N (F.pos i) (F.pos j) ↔
        samePair (i,j) (o.x,o.y) ∨ samePair (i,j) (p.x,p.y) := by
      simp [ContactAdj,contacts,eo,dp,samePair,F.pos_inj.eq_iff]
      tauto
    have unique : ¬ (samePair (i,j) (o.x,o.y) ∧ samePair (i,j) (p.x,p.y)) := by
      simp only [samePair,Prod.swap_prod_mk,Prod.mk.injEq]
      unfold disjointOptions at apart
      grind
    have act : Active N h (F.pos i) (F.pos j) ↔
        (samePair (i,j) (o.x,o.y) ∧ h e ≠ .zero) ∨
        (samePair (i,j) (p.x,p.y) ∧ h d ≠ .zero) := by
      rw [Active,contacts,exists_mem_insert]
      simp only [mem_singleton,exists_eq_left,transfer_active F eo,transfer_active F dp]
    have take (x : ℕ) : Takes N h x ↔ Receives e h x ∨ Receives d h x := by
      simp [Takes,contacts]
    rw [Live,act,take,take,afterDrop,← F.inner,adj_split v,ct,
      transfer_drop F eo ou ov,transfer_drop F dp pu pv]
    by_cases b : BackboneAdj N (F.pos i) (F.pos j)
    · have nc := mt ct.mpr (no_overlap v s b)
      obtain ⟨no,np⟩ := not_or.mp nc
      simp only [no,np,b,false_and,false_or,true_and,true_or]
      exact no_drops _ _ _ _ _ _
    · have left : ¬Up N (F.pos i) (F.pos j) := fun u => b (up_backbone v F u)
      have right : ¬Up N (F.pos j) (F.pos i) := by
        intro u
        have back := up_backbone v F u
        refine b ⟨back.2.1,back.1,back.2.2.1.symm,?_⟩
        rcases back.2.2.2 with a|a|a
        · exact .inr (.inl a)
        · exact .inl a
        · exact .inr (.inr a.symm)
      simp only [b,left,right,false_and,false_or,or_false]
      exact no_backbone _ _ _ _ unique
  refine ⟨o,p,vo,vp,apart,fun h => ⟨h e,h d,spec h⟩,?_⟩
  intro t u
  let h := fun a : Arc => if a = e then t else u
  refine ⟨h,?_⟩
  simpa only [show h e = t by simp [h],show h d = u by simp [h,ne.symm]] using spec h

end LevelTwoWern
