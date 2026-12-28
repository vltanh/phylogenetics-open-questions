module

public import TripartitionFibres.Spine

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

open Network Spot
namespace Spine
variable {d k : ℕ} {x y : Spot d k}
abbrev Assignment (d k : ℕ) := Fin (d + 1) → Option (Fin k)
variable (f : Assignment d k)

def jump : Relation d k := fun u v => ∃ i, u = send k i ∧ v = get d (f i)
def links : Relation d k := fun u v => base u v ∨ jump f u v
abbrev full (f : Assignment d k) := graph (links f)

@[simp] theorem send_inj {i j : Fin (d+1)} : send k i = send k j ↔ i = j := by
  simp [send,Fin.ext_iff]

@[simp] theorem get_inj {i j : Option (Fin k)} : get d i = get d j ↔ i = j := by
  cases i <;> cases j <;> simp [get,g]

@[simp] theorem send_ne_get {i : Fin (d+1)} {j : Option (Fin k)} :
    send k i ≠ get d j := by
  cases j <;> simp [send,get,g,Fin.ext_iff]; omega

theorem jump_neq (e : jump f x y) : ¬ base x y := by
  obtain ⟨i,rfl,rfl⟩ := e
  cases f i <;> simp [base,send,get,g] <;> omega

theorem form : Form (links f) := by
  refine ⟨fun _ _ => Or.inl,fun u v he => ?_⟩
  rcases he with hb | ⟨i,rfl,rfl⟩
  · exact form_base.2 _ _ hb
  refine ⟨?_,send_ne_get⟩
  cases f i <;> simp [sees,send,get,g] <;> omega

@[simp] theorem links_edge : (full f).arc x y = true ↔ base x y ∨ jump f x y := edge

@[simp] theorem jump_from {i : Fin (d+1)} :
    jump f (send k i) y ↔ y = get d (f i) := by simp [jump]

@[simp] theorem jump_to {j : Option (Fin k)} :
    jump f x (get d j) ↔ ∃ i, x = send k i ∧ f i = j := by simp [jump,eq_comm]

theorem no_jump_to (h : ∀ j, y ≠ get d j) : ¬ jump f x y := by
  rintro ⟨i,_,e⟩
  exact h _ e

theorem no_jump_from (h : ∀ i, x ≠ send k i) : ¬ jump f x y := by
  rintro ⟨i,e,_⟩
  exact h _ e

theorem jump_iff : (full f).bypass x y ↔ jump f x y := by
  unfold bypass
  rw [links_edge,cover_iff (form f)]
  exact ⟨fun h => h.1.resolve_left h.2,fun e => ⟨Or.inr e,jump_neq f e⟩⟩

theorem tip_inj (d k : ℕ) : Function.Injective (tip (k := k) d) := by
  intro i j he
  unfold tip at he
  split_ifs at he <;> simp [c,Fin.ext_iff] at he <;> omega

theorem tip_eq (v : Spot d k) :
    (∃ i, tip d i = v) ↔ v = a ∨ v = c d k ∨ ∃ j, v = z j := by
  constructor
  · rintro ⟨i,rfl⟩
    unfold tip
    split_ifs <;> simp
  · rintro (rfl | rfl | ⟨j,rfl⟩)
    · exact ⟨⟨0,by omega⟩,rfl⟩
    · exact ⟨⟨1,by omega⟩,rfl⟩
    · exact ⟨⟨j.val+2,by omega⟩,by simp [tip]⟩

theorem base_parent (v : Spot d k) (h : v ≠ start d k) :
    ∃ x, ∀ y, base y v ↔ y = x := by
  cases v with
  | a =>
    refine ⟨p _ _,fun y => ?_⟩
    cases y <;> simp [base,p,Fin.ext_iff]
  | z i =>
    refine ⟨Spot.h i,fun y => ?_⟩
    cases y <;> simp [base]
  | h j =>
    refine ⟨fork _ j,fun y => ?_⟩
    cases y <;> simp [base,fork,Fin.ext_iff]
  | b i =>
    have hn : i.val ≠ 0 := fun he => h (congrArg b (Fin.ext he))
    refine ⟨b ⟨i.val-1,by omega⟩,fun y => ?_⟩
    cases y <;> simp [base,Fin.ext_iff]; omega

@[simp] theorem in_set {Q : Relation d k} : x ∈ (graph Q).pred y ↔ Q x y :=
  (mem_pred (G := graph Q)).trans edge

@[simp] theorem out_set {Q : Relation d k} : y ∈ (graph Q).succ x ↔ Q x y :=
  (mem_succ (G := graph Q)).trans edge

theorem in_root : (full f).inDegree (start d k) = 0 := by
  rw [← Network.card_pred,card_eq_zero]
  ext v
  have hn : ∀ j : Option (Fin k), start d k ≠ get d j := by
    intro j
    cases j <;> simp [start,get,g,Fin.ext_iff]
  rw [in_set]
  simp only [links,no_jump_to f hn,or_false,notMem_empty,iff_false]
  cases v <;> simp [base,start]

theorem in_one (hy : y ≠ start d k) (he : ∀ j, y ≠ get d j) :
    (full f).inDegree y = 1 := by
  obtain ⟨w,hw⟩ := base_parent _ hy
  rw [← Network.card_pred]
  exact card_eq_one.mpr ⟨w,by ext v;rw [in_set];simp [links,no_jump_to f he,hw]⟩

def many (f : Assignment d k) (j : Option (Fin k)) :=
  (univ.filter (fun i => f i = j)).card

theorem get_ne_start (j : Option (Fin k)) : get d j ≠ start d k :=
  Ne.symm (send_ne_get (i := ⟨0,by omega⟩))

theorem in_get (j : Option (Fin k)) : (full f).inDegree (get d j) = many f j + 1 := by
  obtain ⟨w,hw⟩ := base_parent _ (get_ne_start (d := d) j)
  let t := univ.filter (fun i => f i = j)
  have hi : Function.Injective (send (d := d) k) := fun _ _ he => send_inj.mp he
  have he : (full f).pred (get d j) = insert w (t.image (send k)) := by
    ext v
    rw [in_set]
    simp only [links,hw,jump_to,mem_insert,mem_image,t,mem_filter,mem_univ,true_and]
    exact or_congr_right (exists_congr fun i =>
      ⟨fun e => ⟨e.2,e.1.symm⟩,fun e => ⟨e.2.symm,e.1⟩⟩)
  have hn : w ∉ t.image (send k) := by
    intro h
    obtain ⟨v,hv,ev⟩ := mem_image.mp h
    exact jump_neq f ⟨v,ev.symm,congrArg (get d) (mem_filter.mp hv).2.symm⟩ ((hw _).mpr rfl)
  rw [← Network.card_pred,he,card_insert_of_notMem hn,card_image_of_injective _ hi]
  rfl

theorem many_pos (hs : Function.Surjective f) (j) : 0 < many f j := by
  obtain ⟨i,hi⟩ := hs j
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem many_one (hb : Function.Bijective f) (j) : many f j = 1 := by
  obtain ⟨i,hi⟩ := hb.2 j
  exact card_eq_one.mpr ⟨i,by ext v;simp [← hi,hb.1.eq_iff]⟩

end Spine

end TripartitionFibresChallenge
