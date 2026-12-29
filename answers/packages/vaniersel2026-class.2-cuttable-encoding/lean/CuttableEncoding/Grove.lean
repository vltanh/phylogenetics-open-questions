module

public import CuttableEncoding.Layout
public import CuttableEncoding.Wheel

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Switch

abbrev Node (h : ℕ) := {w : List Bool // w.length < h+3}

noncomputable instance (h : ℕ) : Fintype (Node h) :=
  Fintype.ofInjective (fun w => (⟨⟨w.val.length,w.property⟩,⟨w.val,rfl⟩⟩ :
    Σ i : Fin (h+3), List.Vector Bool i.val)) (by
    intro x y eq
    exact Subtype.ext (congrArg (fun t : Σ i : Fin (h+3), List.Vector Bool i.val => List.Vector.toList t.2) eq))

noncomputable section

inductive Vertex (h s : ℕ)
  | peak (b : Bool)
  | node (side : Bool) (a : Hub) (w : Node h)
  | port (t : Address h) (i : Fin (s+2))
  | leaf (t : Address h) (i : Fin (s+2))
deriving Fintype, DecidableEq

open Vertex

structure Frame (h s : ℕ) where
  wire : Address h ≃ Address h

variable {h s : ℕ} (F : Frame h s)

abbrev Taxa (h s : ℕ) := Address h × Fin (s+2)

def labels (h s : ℕ) : Taxa h s ↪ Vertex h s :=
  ⟨fun x => leaf x.1 x.2,by rintro ⟨a,i⟩ ⟨b,j⟩ h; simp at h; simp [h]⟩

def pair (choice b c : Bool) : Hub := if choice then (c,b) else (b,c)

def half (choice : Bool) (a : Hub) := if choice then a.2 else a.1

def twin (a : Hub) : Hub := (!a.1,a.2)

lemma twin_inv (a : Hub) : twin (twin a) = a := by simp [twin]

lemma twin_ne (a : Hub) : twin a ≠ a := by rcases a with ⟨b,c⟩; cases b <;> decide +revert

lemma half_pair (choice b c : Bool) : half choice (pair choice b c) = b := by
  cases choice <;> rfl

lemma hits (choice : Bool) (a : Hub) :
    a = pair choice (half choice a) false ∨ a = pair choice (half choice a) true := by
  rcases a with ⟨b,c⟩
  cases choice <;> cases b <;> cases c <;> simp [half,pair]

def emptyNode (h : ℕ) : Node h := ⟨[],by simp⟩

def root (r : Bool) (a : Hub) : Vertex h s := node r a (emptyNode h)

def apex (choice r : Bool) (a : Hub) : Vertex h s :=
  if r then root true (twin a) else peak (half choice a)

def over (choice r : Bool) (a : Hub) (w : Node h) : Vertex h s :=
  if w.val = [] then apex choice r a else
    node r a ⟨w.val.tail,by have := w.property; simp; omega⟩

def channel (r : Bool) : Address h ≃ Address h := if r then F.wire else Equiv.refl _

def endAt (s : ℕ) (r : Bool) : Fin (s+2) := if r then Fin.last _ else 0

def parent (r : Bool) (t : Address h) : Vertex h s :=
  let a := channel F r t
  node r a.1 ⟨a.2.toList.tail,by simp⟩

def tip (r : Bool) (a : Address h) : Vertex h s :=
  port ((channel F r).symm a) (endAt s r)

def feed (r : Bool) (a : Hub) (w : List Bool) (hw : w.length ≤ h+3) : Vertex h s :=
  if g : w.length < h+3 then node r a ⟨w,g⟩ else tip F r (a,⟨w,by omega⟩)

def child (r : Bool) (a : Hub) (w : Node h) (b : Bool) : Vertex h s :=
  feed F r a (b :: w.val) (by have := w.property; simp; omega)

def prev (t : Address h) (i : Fin (s+2)) : Vertex h s :=
  if g : i.val = 0 then parent F false t else port t ⟨i.val-1,by omega⟩

def next (t : Address h) (i : Fin (s+2)) : Vertex h s :=
  if g : i.val+1 < s+2 then port t ⟨i.val+1,g⟩ else parent F true t

def adj (choice : Bool) : Vertex h s → Vertex h s → Prop
  | .peak b, v => v = peak (!b) ∨ v = root false (pair choice b false) ∨
                  v = root false (pair choice b true)
  | .node r a w, v => v = over choice r a w ∨ v = child F r a w false ∨ v = child F r a w true
  | .port t i, v => v = leaf t i ∨ v = prev F t i ∨ v = next F t i
  | .leaf t i, v => v = port t i

def rank : Vertex h s → ℕ
  | .peak _ => 0
  | .node _ _ w => w.val.length+1
  | .port _ _ => h+4
  | .leaf _ _ => h+5

lemma rank_over (choice r : Bool) (a : Hub) (w : Node h) :
    rank (over (s := s) choice r a w) ≤ w.val.length+1 := by
  unfold over
  split
  · cases r <;> simp [apex,root,emptyNode,rank]
  simp [rank]

lemma rank_child (r : Bool) (a : Hub) (w : Node h) (b : Bool) :
    rank (child F r a w b) = w.val.length+2 := by
  unfold child feed
  have := w.property
  split
  · rfl
  rename_i e
  rw [List.length_cons] at e
  simp [tip,rank]
  omega

lemma child_ne (r : Bool) (a : Hub) (w : Node h) :
    child F r a w false ≠ child F r a w true := by
  unfold child feed
  split <;> split <;> simp [tip]
  intro eq
  have h := congrArg (fun x : Address h => x.2.toList) eq
  simp [List.Vector.toList] at h

lemma over_ne (choice r : Bool) (a : Hub) (w : Node h) :
    node (s := s) r a w ≠ over choice r a w := by
  unfold over
  split
  · cases r
    · simp [apex]
    simp [apex,root,(twin_ne a).symm]
  · intro he
    have hh := congrArg (fun x : Node h => x.val.length) (node.inj he).2.2
    simp at hh
    have := List.length_pos_of_ne_nil (by assumption : w.val ≠ [])
    omega

lemma pin_ne (t : Address h) (i : Fin (s+2)) :
    prev F t i ≠ next F t i ∧ leaf t i ≠ prev F t i ∧ leaf t i ≠ next F t i := by
  unfold prev next
  split <;> split <;> simp [parent,Fin.ext_iff]

end

end Switch

end CuttableEncodingProof
