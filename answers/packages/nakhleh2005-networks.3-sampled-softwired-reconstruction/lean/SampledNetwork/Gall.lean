module

public import SampledNetwork.Tables

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section


namespace Gall
open Network
variable {g : ℕ} {bits : Fin g → Bool} {u v w : Fin (g-1) ⊕ Fin g × Fin 7} {j : Fin g}


abbrev Vtx (g : ℕ) := Fin (g-1) ⊕ Fin g × Fin 7
abbrev Tax (g : ℕ) := Fin g × Fin 3
abbrev Node := Fin 7

def children : Node → List Node := ![[1,2],[3,4],[3,5],[6],[],[],[]]

def time : Node → ℕ := ![0,1,1,1,2,2,2]

def slot (b : Bool) : Fin 3 → Node :=
  if b then ![4,6,5] else ![4,5,6]

def localTable (b : Bool) : Table 7 3 where
  edge u v := (children u).contains v
  root := 0
  leaf := ⟨slot b,by
    exact (show ∀ c, ∀ i j, slot c i = slot c j → i = j by decide +kernel) b⟩
  time := time

lemma small : ∀ b, (localTable b).good ∧ (localTable b).all_trees := by decide +kernel

def arc : Vtx g → Vtx g → Prop
  | .inl k, .inl l => l.val = k.val + 1
  | .inl k, .inr (i,x) => x = 0 ∧
      (i.val = k.val ∨ (i.val = k.val + 1 ∧ i.val = g - 1))
  | .inr _, .inl _ => False
  | .inr (i,x), .inr (j,y) => i = j ∧ (children x).contains y

def root (pos : 0 < g) : Vtx g :=
  if h : 0 < g-1 then .inl ⟨0,h⟩ else .inr (⟨0,pos⟩,0)

def rank : Vtx g → ℕ
  | .inl k => k.val
  | .inr (_,x) => g + x.val

def age : Vtx g → ℕ
  | .inl k => k.val
  | .inr (_,x) => g + time x

def tip (bits : Fin g → Bool) (a : Tax g) : Vtx g := .inr (a.1,slot (bits a.1) a.2)

def net (pos : 0 < g) (bits : Fin g → Bool) : Network (Vtx g) (Tax g) where
  arc := arc
  root := root pos
  leaf := ⟨tip bits,by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain ⟨rfl,e⟩ := Prod.mk.inj (Sum.inr.inj h)
    exact Prod.ext rfl ((localTable (bits i)).leaf.injective e)⟩

def sw (flags : Fin g → Bool) : Vtx g → Vtx g
  | .inl k => .inl k
  | .inr (i,_) => .inr (i,if flags i then 1 else 2)

lemma forward (a : arc u v) : rank u < rank v := by
  rcases u with k|⟨i,x⟩ <;> rcases v with l|⟨j,y⟩ <;> simp only [arc,rank] at *
  · omega
  · omega
  exact Nat.add_lt_add_left ((small false).1.1 x y a.2) _

variable (pos : 0 < g)

lemma incoming_start (i : Fin g) (a : arc u (.inr (i,0))) :
    ∃ k : Fin (g-1), u = .inl k ∧
      (i.val = k.val ∨ (i.val = k.val+1 ∧ i.val = g-1)) := by
  rcases u with k|⟨j,y⟩
  · exact ⟨k,rfl,a.2⟩
  exact (Nat.not_lt_zero _ ((small false).1.1 y 0 a.2)).elim

lemma unique_start (i : Fin g) (a : arc u (.inr (i,0))) (b : arc v (.inr (i,0))) : u = v := by
  obtain ⟨k,rfl,ka⟩ := incoming_start i a
  obtain ⟨l,rfl,la⟩ := incoming_start i b
  exact congrArg Sum.inl (Fin.ext (by omega))

lemma stem {x : Vtx g} (base : (∃ k, x = .inl k) ∨ ∃ j, x = .inr (j,0)) :
    (x = root pos ∧ ∀ p, ¬arc p x) ∨
    (x ≠ root pos ∧ ∃ p, ∀ y, arc y x ↔ y = p) := by
  rcases base with ⟨k,rfl⟩|⟨i,rfl⟩
  · have big : 0 < g-1 := Nat.zero_lt_of_lt k.isLt
    by_cases zero : k.val = 0
    · left
      refine ⟨by simp [root,big,Fin.ext_iff,zero],?_⟩
      rintro (l|⟨_,_⟩) <;> simp [arc,zero]
    right
    refine ⟨?_,.inl ⟨k.val-1,by omega⟩,?_⟩
    · simp [root,big,Fin.ext_iff,zero]
    rintro (l|⟨_,_⟩) <;> simp [arc,Fin.ext_iff]; omega
  by_cases big : 0 < g-1
  · right
    have ex : ∃ p, arc p (.inr (i,0)) := by
      by_cases hi : i.val < g-1
      · exact ⟨.inl ⟨i.val,hi⟩,rfl,.inl rfl⟩
      exact ⟨.inl ⟨i.val-1,by omega⟩,rfl,.inr ⟨by simp;omega,by omega⟩⟩
    obtain ⟨p,a⟩ := ex
    exact ⟨by simp [root,big],p,fun _ =>
      ⟨fun b => unique_start i b a,fun e => e.symm ▸ a⟩⟩
  left
  refine ⟨by simp [root,big,Fin.ext_iff];omega,?_⟩
  intro p a
  obtain ⟨k,_,_⟩ := incoming_start _ a
  omega

lemma base_degrees {x : Vtx g} (base : (∃ k, x = .inl k) ∨ ∃ j, x = .inr (j,0)) :
    (x = root pos ∧ (net pos bits).indegree x = 0) ∨
    (x ≠ root pos ∧ (net pos bits).indegree x = 1) := by
  rcases stem pos base with ⟨e,no⟩|⟨e,p,pa⟩
  · exact .inl ⟨e,card_eq_zero.mpr (show (net pos bits).pa x = ∅ by
      ext v; simp [pa,net,no])⟩
  right
  exact ⟨e,card_eq_one.mpr ⟨p,show (net pos bits).pa x = {p} by
    ext v; simp [Network.pa,net,pa]⟩⟩

lemma joints (k : Fin (g-1)) : (net pos bits).outdegree (.inl k) = 2 := by
  let l : Fin g := ⟨k.val,by omega⟩
  by_cases h : k.val + 1 < g-1
  · let m : Fin (g-1) := ⟨k.val+1,h⟩
    apply card_eq_two.mpr
    refine ⟨.inr (l,0),.inl m,by simp,?_⟩
    change (net pos bits).ch (.inl k) = {_,_}
    ext y
    rw [Network.mem_ch]
    rcases y with u|⟨i,x⟩ <;> simp [net,arc,l,m,Fin.ext_iff,-Fin.val_eq_zero_iff]; omega
  let j : Fin g := ⟨k.val+1,by omega⟩
  apply card_eq_two.mpr
  refine ⟨.inr (l,0),.inr (j,0),by simp [l,j,Fin.ext_iff],?_⟩
  change (net pos bits).ch (.inl k) = {_,_}
  ext y
  rw [Network.mem_ch]
  rcases y with u|⟨i,x⟩ <;> simp [net,arc,l,j,Fin.ext_iff,-Fin.val_eq_zero_iff] <;> omega

lemma outer (j : Fin g) (x : Node) :
    (net pos bits).outdegree (.inr (j,x)) = (localTable (bits j)).output x := by
  let f (v : Node) : Vtx g := .inr (j,v)
  have eq : (net pos bits).ch (.inr (j,x)) = ((localTable (bits j)).net.ch x).image f := by
    ext y
    rcases y with k|⟨i,u⟩ <;> simp [net,arc,localTable,Table.net,f,eq_comm,and_comm]
  have inj : Function.Injective f := fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2
  rw [← ch_card,eq,card_image_of_injective _ inj,ch_card,Table.outs]

lemma inner (j : Fin g) {x : Node} (ne : x ≠ 0) :
    (net pos bits).indegree (.inr (j,x)) = (localTable (bits j)).input x := by
  let f (v : Node) : Vtx g := .inr (j,v)
  have eq : (net pos bits).pa (.inr (j,x)) = ((localTable (bits j)).net.pa x).image f := by
    ext y
    rcases y with k|⟨i,u⟩ <;> simp [net,arc,localTable,Table.net,f,ne,eq_comm,and_comm]
  have inj : Function.Injective f := fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2
  rw [← pa_card,eq,card_image_of_injective _ inj,pa_card,Table.ins]

end Gall

end

end SampledNetwork
