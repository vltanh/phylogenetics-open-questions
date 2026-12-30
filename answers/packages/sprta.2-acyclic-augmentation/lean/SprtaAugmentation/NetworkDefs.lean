module

public import SprtaAugmentation.DisplayDefs
public import Mathlib.Data.Multiset.AddSub

@[expose] public section

namespace SprtaAugmentation

/-- U at a tip is a degree-two boundary marker. The marker and the unary
stem are suppressed for the unplanted binary network. -/
inductive Node (A E : Type*) where
  | stem
  | up (x : A)
  | tail (e : E)
  | mid (x : A)
  | head (e : E)
  | low (x : A)

structure Gate (N : Type*) where
  key : N
  parent : N
  other : Option N

variable {N A E : Type*}

def Gate.fromNode (g : Gate N) (i : N) : Prop :=
  i = g.parent ∨ g.other = some i

def Arc (g : List (Gate N)) (x y : N) : Prop :=
  ∃ a ∈ g, a.key = y ∧ a.fromNode x

def Ready (P : N → Prop) : List (Gate N) → Prop
  | [] => True
  | a :: g => (∀ i, a.fromNode i → P i) ∧ Ready (fun i => P i ∨ i = a.key) g

def grow (P : N → Prop) (g : List (Gate N)) (i : N) : Prop :=
  P i ∨ i ∈ g.map Gate.key

def cascade (f : E → N) (g : E → Option N) : N → List E → List (Gate N)
  | _, [] => []
  | p, e :: es => ⟨f e, p, g e⟩ :: cascade f g (f e) es

def endAt (f : E → N) : N → List E → N
  | p, [] => p
  | _, e :: es => endAt f (f e) es

open Node

def high (p : Node A E) (s : List E) (x : A) : List (Gate (Node A E)) :=
  cascade tail (fun _ => none) p s ++ [⟨up x, endAt tail p s, none⟩]

def deep (p : Node A E) (h : List E) (x : A) : List (Gate (Node A E)) :=
  cascade head (fun e => some (tail e)) p h ++ [⟨low x, endAt head p h, none⟩]

def Tree.upper : Node A E → Tree A E → List (Gate (Node A E))
  | p, .tip x _ s => high p s x
  | p, .fork x _ s l r => high p s x ++ l.upper (.up x) ++ r.upper (.up x)

def Tree.lower : Node A E → Tree A E → List (Gate (Node A E))
  | p, .tip x h _ => deep p h x
  | p, .fork x h _ l r => deep p h x ++ l.lower (.low x) ++
      [⟨mid x, up r.first, some (low x)⟩] ++ r.lower (.mid x)

def Tree.script (t : Tree A E) : List (Gate (Node A E)) :=
  t.upper stem ++ t.lower (.up t.first)

def Tree.indexed (t : Tree A E) : Prop :=
  (t.script.map Gate.key).Nodup ∧ t.inputs.Perm t.outputs

def bag (f : A → N) (s : List A) : Multiset N := ↑(s.map f)

def parents (g : List (Gate N)) : Multiset N := bag Gate.parent g

def sources (g : List (Gate N)) : Multiset N := ↑(g.filterMap Gate.other)

def mergesAt (g : List (Gate N)) : Multiset N :=
  ↑(g.filterMap fun a => a.other.map (fun _ => a.key))

def Tree.arities (t : Tree A E) : Prop :=
  let u : Multiset (Node A E) := bag up t.forks
  let z : Multiset (Node A E) := bag up t.leaves
  let l : Multiset (Node A E) := bag low t.forks
  let w : Multiset (Node A E) := bag low t.leaves
  let a : Multiset (Node A E) := bag tail t.outputs
  let b : Multiset (Node A E) := bag head t.inputs
  let c : Multiset (Node A E) := bag mid t.forks
  bag Gate.key t.script = u + z + l + w + a + b + c ∧
  parents t.script = {stem} + u + u + z + l + a + b + c ∧
  sources t.script = a + l ∧ mergesAt t.script = b + c

end SprtaAugmentation
