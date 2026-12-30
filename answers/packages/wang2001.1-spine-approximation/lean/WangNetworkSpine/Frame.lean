module

public import WangNetworkSpine.Defs

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m k h : ℕ} {M : Matrix n m} {P Q R : Sites m}
  {F S U : Finset (Sites m)} {A : Sites m}


/-- A topological prefix before taxon copies are attached. -/
structure Frame (m : ℕ) where
  size : ℕ
  state : ℕ → Sites m
  pred : ℕ → Finset ℕ

variable {G : Frame m} {v w p q : ℕ} {B : Finset ℕ}

namespace Frame

def seen (G : Frame m) := (range G.size).image G.state

def ends (G : Frame m) (v : ℕ) := ∀ w < G.size, v ∉ G.pred w

def score (G : Frame m) := ((range G.size).filter (fun v => (G.pred v).card = 2)).card

structure Correct (G : Frame m) : Prop where
  pos : 0 < G.size
  root : G.pred 0 = ∅
  zero : G.state 0 = ∅
  degree : ∀ v < G.size, v ≠ 0 → (G.pred v).card = 1 ∨ (G.pred v).card = 2
  earlier : ∀ v < G.size, ∀ p ∈ G.pred v, p < v
  mono : ∀ v < G.size, (G.pred v).card = 1 → ∀ p ∈ G.pred v, G.state p ⊆ G.state v
  inherited : ∀ v < G.size, (G.pred v).card = 2 → ∀ j, ∃ p ∈ G.pred v,
    j ∈ G.state v ↔ j ∈ G.state p
  unique : ∀ v < G.size, (G.pred v).card = 1 → ∀ p ∈ G.pred v, ∀ w < v,
    G.state w ∩ G.state v ⊆ G.state p
  distinct : ∀ v < G.size, ∀ w < G.size, G.state v = G.state w → v = w

lemma mem_seen : Q ∈ G.seen ↔ ∃ v < G.size, G.state v = Q := by simp [seen]

lemma seen_of (G : Frame m) (i : ℕ) (h : i < G.size) : G.state i ∈ G.seen :=
  mem_seen.mpr ⟨i,h,rfl⟩

def push (G : Frame m) (Q : Sites m) (B : Finset ℕ) : Frame m :=
  ⟨G.size+1, Function.update G.state G.size Q, Function.update G.pred G.size B⟩

lemma push_eq (G : Frame m) (Q : Sites m) (B : Finset ℕ) (e : v < G.size) :
    (G.push Q B).state v = G.state v ∧ (G.push Q B).pred v = G.pred v := by
  simp [push,ne_of_lt e]

lemma push_seen (G : Frame m) (Q : Sites m) (B : Finset ℕ) :
    (G.push Q B).seen = insert Q G.seen := by
  ext x
  rw [mem_seen,mem_insert,mem_seen]
  constructor
  · rintro ⟨v,h,rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with t|rfl
    · exact Or.inr ⟨v,t,(G.push_eq Q B t).1.symm⟩
    · left; simp [push]
  rintro (rfl|⟨v,h,rfl⟩)
  · exact ⟨G.size,Nat.lt_succ_self _,by simp [push]⟩
  · exact ⟨v,Nat.lt_succ_of_lt h,(G.push_eq Q B h).1⟩

lemma push_score (G : Frame m) (Q : Sites m) (B : Finset ℕ) :
    (G.push Q B).score = G.score + if B.card = 2 then 1 else 0 := by
  have e : (range G.size).filter (fun v => ((G.push Q B).pred v).card = 2) =
      (range G.size).filter (fun v => (G.pred v).card = 2) := by
    exact filter_congr fun i t => by rw [(G.push_eq Q B (mem_range.mp t)).2]
  have d : G.size ∉ (range G.size).filter (fun v => (G.pred v).card = 2) := by simp
  unfold score
  rw [show (G.push Q B).size = G.size+1 from rfl,range_add_one,filter_insert,e]
  by_cases h : B.card = 2 <;> simp [push,h,d]

lemma push_old (e : ends (G.push Q B) v) : ends G v := by
  intro x k
  rw [← (G.push_eq Q B k).2]
  exact e x (Nat.lt_succ_of_lt k)

lemma push_ne (e : ends (G.push Q B) v) : v ∉ B := by
  simpa [push] using e G.size (Nat.lt_succ_self _)

structure Next (G : Frame m) (Q : Sites m) (B : Finset ℕ) : Prop where
  new : Q ∉ G.seen
  degree : B.card = 1 ∨ B.card = 2
  earlier : ∀ p ∈ B, p < G.size
  mono : B.card = 1 → ∀ p ∈ B, G.state p ⊆ Q
  inherited : B.card = 2 → ∀ j, ∃ p ∈ B, j ∈ Q ↔ j ∈ G.state p
  unique : B.card = 1 → ∀ p ∈ B, ∀ w < G.size, G.state w ∩ Q ⊆ G.state p

lemma push_correct (t : G.Correct) (d : G.Next Q B) : (G.push Q B).Correct := by
  have es {x : ℕ} (h : x < G.size) := G.push_eq Q B h
  have q : (G.push Q B).state G.size = Q := by simp [push]
  have b : (G.push Q B).pred G.size = B := by simp [push]
  refine ⟨Nat.zero_lt_succ _,(es t.pos).2.trans t.root,(es t.pos).1.trans t.zero,?_,?_,?_,?_,?_,?_⟩
  · intro i u h
    rcases Nat.lt_succ_iff_lt_or_eq.mp u with g|rfl
    · rw [(es g).2]; exact t.degree i g h
    rw [b]; exact d.degree
  · intro i u
    rcases Nat.lt_succ_iff_lt_or_eq.mp u with g|rfl
    · rw [(es g).2]; exact t.earlier i g
    rw [b]; exact d.earlier
  · intro i u
    rcases Nat.lt_succ_iff_lt_or_eq.mp u with g|rfl
    · rw [(es g).2,(es g).1]
      intro z p h
      rw [(es ((t.earlier _ g _ h).trans g)).1]
      exact t.mono _ g z _ h
    rw [b,q]
    intro z p h
    rw [(es (d.earlier _ h)).1]
    exact d.mono z _ h
  · intro i u
    rcases Nat.lt_succ_iff_lt_or_eq.mp u with g|rfl
    · rw [(es g).2,(es g).1]
      intro z j
      obtain ⟨p,h,f⟩ := t.inherited _ g z j
      exact ⟨p,h,by rw [(es ((t.earlier _ g _ h).trans g)).1];exact f⟩
    rw [b,q]
    intro z j
    obtain ⟨p,h,f⟩ := d.inherited z j
    exact ⟨p,h,by rw [(es (d.earlier _ h)).1];exact f⟩
  · intro i u
    rcases Nat.lt_succ_iff_lt_or_eq.mp u with g|rfl
    · rw [(es g).2,(es g).1]
      intro z p h w j
      rw [(es ((t.earlier _ g _ h).trans g)).1,(es (j.trans g)).1]
      exact t.unique _ g z _ h _ j
    rw [b,q]
    intro z p h w j
    rw [(es (d.earlier _ h)).1,(es j).1]
    exact d.unique z _ h _ j
  · intro i u j w
    rcases Nat.lt_succ_iff_lt_or_eq.mp u with g|rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp w with a|rfl
    · rw [(es g).1,(es a).1]; exact t.distinct _ g _ a
    · rw [(es g).1,q]; exact fun e => False.elim (d.new (mem_seen.mpr ⟨_,g,e⟩))
    · rw [(es a).1,q]; exact fun e => False.elim (d.new (mem_seen.mpr ⟨_,a,e.symm⟩))
    · exact fun _ => rfl

end Frame

end
end WangNetworkSpineChallenge
