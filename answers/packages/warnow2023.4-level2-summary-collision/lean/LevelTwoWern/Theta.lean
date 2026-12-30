module
public import LevelTwoWern.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern.Theta
open Finset Relation
open scoped Classical

def nodes : Finset ℕ := {7,8,9,10,11,12,13,14,15}

def links : ℕ → Finset ℕ
  | 7 => {9,10,13}
  | 8 => {9,12,15}
  | 9 => {7,8}
  | 10 => {7,11}
  | 11 => {10,12}
  | 12 => {11,8}
  | 13 => {7,14}
  | 14 => {13,15}
  | 15 => {14,8}
  | _ => ∅

def Thick (N : Network) (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, b ≠ c ∧ UAdj N a b ∧ UAdj N a c

structure Fixed (N : Network) : Prop where
  live : ∀ a ∈ nodes, a ∈ N.vertices.erase N.root
  edge : ∀ a ∈ nodes, ∀ b ∈ nodes, UAdj N a b ↔ b ∈ links a
  core : ∀ S, Thick N S → S ⊆ nodes

lemma raw_symm {N : Network} {a b : ℕ} (h : RawAdj N a b) : RawAdj N b a := h.symm

lemma adj_symm {N : Network} {a b : ℕ} (h : UAdj N a b) : UAdj N b a := by
  obtain ⟨ha,hb,ne,h⟩ := h
  exact ⟨hb,ha,ne.symm,h.imp raw_symm fun q => ⟨raw_symm q.2,raw_symm q.1⟩⟩

lemma thick_cycle {N : Network} {cL : List ℕ} (h : Cycle N cL) : Thick N cL.toFinset := by
  obtain ⟨a,t,eq,len,nodup,walk⟩ := h
  have first : cL[0] = a := by subst cL; rfl
  have step (i j : ℕ) (hi : i < cL.length) (hj : j < cL.length)
      (s : i+1 = j ∨ i+1 = cL.length ∧ j = 0) : UAdj N cL[i] cL[j] := by
    have e := List.isChain_iff_getElem.mp walk i (by simp; omega)
    rw [List.getElem_append_left hi] at e
    rcases s with rfl|⟨endAt,rfl⟩
    · rwa [List.getElem_append_left hj] at e
    · rw [List.getElem_append_right endAt.ge] at e
      simpa [endAt,first] using e
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
  let left := if i = 0 then cL.length - 1 else i - 1
  let right := if i+1 = cL.length then 0 else i+1
  have hl : left < cL.length := by unfold left; split <;> omega
  have hr : right < cL.length := by unfold right; split <;> omega
  refine ⟨cL[left],List.mem_toFinset.mpr (List.getElem_mem hl),
    cL[right],List.mem_toFinset.mpr (List.getElem_mem hr),?_,?_,?_⟩
  · intro e
    have := nodup.getElem_inj_iff.mp e
    unfold left right at this
    split_ifs at this <;> omega
  · exact adj_symm (step left i hl hi (by unfold left; split <;> omega))
  · exact step i right hi hr (by unfold right; split <;> omega)

private lemma large {N : Network} (h : Fixed N) (S : Finset ℕ) (hs : Thick N S)
    (hne : S.Nonempty) : 6 ≤ S.card := by
  have inK := h.core S hs
  have pair (x a b : ℕ) (eq : links x = {a,b}) (hx : x ∈ S) : a ∈ S ∧ b ∈ S := by
    obtain ⟨u,hu,v,hv,ne,p,q⟩ := hs x hx
    have l := (h.edge x (inK hx) u (inK hu)).mp p
    have r := (h.edge x (inK hx) v (inK hv)).mp q
    rw [eq] at l r
    simp only [mem_insert,mem_singleton] at l r
    grind
  have triple (x a b c : ℕ) (eq : links x = {a,b,c}) (hx : x ∈ S) :
      (a ∈ S ∧ b ∈ S) ∨ (a ∈ S ∧ c ∈ S) ∨ (b ∈ S ∧ c ∈ S) := by
    obtain ⟨u,hu,v,hv,ne,p,q⟩ := hs x hx
    have l := (h.edge x (inK hx) u (inK hu)).mp p
    have r := (h.edge x (inK hx) v (inK hv)).mp q
    rw [eq] at l r
    simp only [mem_insert,mem_singleton] at l r
    grind
  have b := triple 8 9 12 15 rfl
  have c := pair 9 7 8 rfl
  have d := pair 10 7 11 rfl
  have e := pair 11 10 12 rfl
  have f := pair 12 11 8 rfl
  have g := pair 13 7 14 rfl
  have i := pair 14 13 15 rfl
  have j := pair 15 14 8 rfl
  have top : 7 ∈ S := by
    obtain ⟨x,hx⟩ := hne
    have k := inK hx
    simp only [nodes,mem_insert,mem_singleton] at k
    grind
  rcases triple 7 9 10 13 rfl top with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · have sub : ({7,8,9,10,11,12} : Finset ℕ) ⊆ S := by intro t ht; simp only [mem_insert,mem_singleton] at ht; grind
    exact le_trans (by decide) (card_le_card sub)
  · have sub : ({7,8,9,13,14,15} : Finset ℕ) ⊆ S := by intro t ht; simp only [mem_insert,mem_singleton] at ht; grind
    exact le_trans (by decide) (card_le_card sub)
  · have sub : ({7,8,10,11,12,13} : Finset ℕ) ⊆ S := by intro t ht; simp only [mem_insert,mem_singleton] at ht; grind
    exact le_trans (by decide) (card_le_card sub)

lemma girth {N : Network} (h : Fixed N) : GirthSix N := by
  intro c hc
  have thick := thick_cycle hc
  obtain ⟨a,t,rfl,_,nodup,_⟩ := hc
  rw [← List.toFinset_card_of_nodup nodup]
  exact large h _ thick ⟨a,by simp⟩

end LevelTwoWern.Theta
