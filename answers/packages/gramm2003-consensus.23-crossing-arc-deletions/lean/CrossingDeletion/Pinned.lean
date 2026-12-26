module
public import CrossingDeletion.Promises
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

variable {es M N : List Pair} {pss : List (Pair × Choice)} {F : Finset Pair}


theorem guarantee (hc : Cover t (pss.map Prod.fst)) (h : Specification s t ka kb pss)
    (hp : p ∈ pins pss) :
    s.letter p.1 = t.letter p.2 ∧
    ∃ x ∈ pins pss, ∃ y ∈ pins pss, (p = x ∨ p = y) ∧
      edgeAt s (x.1,y.1) ∧ edgeAt t (x.2,y.2) ∧
      (x.1,y.1) ∈ keptArcs pss ∧ (x.2,y.2) ∈ pss.map Prod.fst := by
  obtain ⟨e,u,v,a,b⟩ := pins_iff.mp hp
  obtain ⟨l,r,z,f,g,_⟩ := keep_iff.mp (h _ a)
  refine ⟨?_,(u,e.1),pins_iff.mpr ⟨_,_,_,a,.inl rfl⟩,
    (v,e.2),pins_iff.mpr ⟨_,_,_,a,.inr rfl⟩,b,⟨l,r,z⟩,selected_edge hc a,
    kept_iff.mpr ⟨e,a⟩,List.mem_map_of_mem a⟩
  rcases b with rfl|rfl
  · exact f
  exact g

theorem active_pin (hc : Cover t (pss.map Prod.fst)) (h : Specification s t ka kb pss)
    (hp : p ∈ pins pss) : p.1 ∈ s.pos := by
  obtain ⟨_,x,_,y,_,e,⟨a,b,_⟩,_⟩ := guarantee hc h hp
  rcases e with rfl|rfl
  · exact a
  exact b

theorem isolated_pin (hs : Valid s) (ht : Valid t)
    (hc : Cover t (pss.map Prod.fst)) (h : Specification s t ka kb pss)
    (hp : p ∈ pins pss) (hq : q.1 ∈ s.pos ∧ q.2 ∈ t.pos) :
    ¬(kept s pss).arc p.1 q.1 ∧ ¬(kept s pss).arc q.1 p.1 ∧
    ¬(rest t pss).arc p.2 q.2 ∧ ¬(rest t pss).arc q.2 p.2 := by
  obtain ⟨_,x,_,y,_,e,a,b,r,l⟩ := guarantee hc h hp
  have stop {s : Word} (hs : Valid s) {i j : ℕ} (he : edgeAt s (i,j))
      (es : List Pair) (hm : (i,j) ∈ es) {u v : ℕ} (hu : u = i ∨ u = j) (hv : v ∈ s.pos) :
      ¬(s.arc u v ∧ (u,v) ∉ es) ∧ ¬(s.arc v u ∧ (v,u) ∉ es) := by
    have a : u ∈ s.pos := by rcases hu with rfl|rfl; exact he.1; exact he.2.1
    constructor
    · rintro ⟨f,g⟩
      exact g ((hs.eq_edge he (show edgeAt s (u,v) from ⟨a,hv,f⟩) hu (.inl rfl)) ▸ hm)
    rintro ⟨f,g⟩
    exact g ((hs.eq_edge he (show edgeAt s (v,u) from ⟨hv,a,f⟩) hu (.inr rfl)) ▸ hm)
  rw [rest_arc,rest_arc]
  have z := stop hs a _ r (u := p.1) (e.imp (congrArg Prod.fst) (congrArg Prod.fst)) hq.1
  exact ⟨z.1,z.2,stop ht b _ l (e.imp (congrArg Prod.snd) (congrArg Prod.snd)) hq.2⟩

theorem restore_rule (hc : Cover t (pss.map Prod.fst)) (h : Specification s t ka kb pss)
    (order : Chain E) (act : ∀ p ∈ E, p.1 ∈ s.pos ∧ p.2 ∈ (rest t pss).pos)
    (ht : Valid t) (all : ∀ p ∈ pins pss, p ∈ E) (hp : p ∈ E) (hq : q ∈ E) :
    (s.arc p.1 q.1 ↔ t.arc p.2 q.2) ↔
      ((kept s pss).arc p.1 q.1 ↔ (rest t pss).arc p.2 q.2) := by
  have z : (p.1,q.1) ∈ keptArcs pss ↔ (p.2,q.2) ∈ pss.map Prod.fst := by
    constructor
    · intro e
      obtain ⟨w,r⟩ := kept_iff.mp e
      have a := order.inj hp (all _ (pins_iff.mpr ⟨_,_,_,r,.inl rfl⟩)) (.inl rfl)
      have b := order.inj hq (all _ (pins_iff.mpr ⟨_,_,_,r,.inr rfl⟩)) (.inl rfl)
      have eq : (p.2,q.2) = w := by
        have l : p.2 = w.1 := congrArg Prod.snd a
        have r := congrArg Prod.snd b
        change q.2 = w.2 at r
        rw [l,r]
      rw [eq]
      exact List.mem_map_of_mem r
    intro e
    obtain ⟨⟨w,c⟩,r,g⟩ := List.mem_map.mp e
    change w = (p.2,q.2) at g
    subst w
    cases c with
    | dropLeft => exact False.elim (((rest_mem ht).mp (act _ hp).2).2 (dropped_iff.mpr ⟨_,r,rfl⟩))
    | dropRight => exact False.elim (((rest_mem ht).mp (act _ hq).2).2 (dropped_iff.mpr ⟨_,r,rfl⟩))
    | keep i j =>
      have a := order.inj hp (all _ (pins_iff.mpr ⟨_,_,_,r,.inl rfl⟩)) (.inr rfl)
      have b := order.inj hq (all _ (pins_iff.mpr ⟨_,_,_,r,.inr rfl⟩)) (.inr rfl)
      have u : p.1 = i := congrArg Prod.fst a
      have v : q.1 = j := congrArg Prod.fst b
      rw [u,v]
      exact kept_iff.mpr ⟨_,r⟩
  rw [rest_arc]
  change _ ↔ ((s.arc p.1 q.1 ∧ (p.1,q.1) ∉ keptArcs pss) ↔ _)
  by_cases e : (p.1,q.1) ∈ keptArcs pss
  · obtain ⟨w,a⟩ := kept_iff.mp e
    have u : s.arc p.1 q.1 := (keep_iff.mp (h _ a)).2.2.1
    have v : t.arc p.2 q.2 := (hc.2.1 _ (z.mp e)).2.2
    tauto
  tauto

end CrossingDeletion
