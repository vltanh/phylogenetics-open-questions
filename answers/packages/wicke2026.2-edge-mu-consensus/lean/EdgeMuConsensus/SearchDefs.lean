module

public import EdgeMuConsensus.Model

set_option autoImplicit false

@[expose] public section

namespace EdgeMuConsensusDraft

open Finset
open scoped Classical

abbrev Vec (X : Type*) := X → ℕ

inductive Tag | tree | hybrid | root
  deriving DecidableEq

def copies : Tag → ℕ
  | .hybrid => 2
  | _ => 1

variable {X : Type*}

def foot (u : Vec X) : Set X := {x | u x ≠ 0}

def apart (u v : Vec X) : Prop := ∀ x, u x = 0 ∨ v x = 0

def visible (O : Finset (Vec X)) (u : Vec X) : Prop :=
  ∃ z ∈ O, ∃ k : ℕ, ∀ x, u x ≠ 0 → z x = 2^k * u x

noncomputable def signature (O : Finset (Vec X)) (u : Vec X) : Set X × Option (Vec X) :=
  (foot u, if visible O u then some u else none)

def agrees (O : Finset (Vec X)) (u v : Vec X) : Prop := signature O u = signature O v

def LocalPrice (O : Finset (Vec X)) (price : Tag → Vec X → ℚ) : Prop :=
  ∀ t u v, agrees O u v → price t u = price t v

noncomputable def tariff {I : Type*} [Fintype I] (O : Finset (Vec X))
    (w : I → ℚ) (input : I → Tag → Vec X → ℕ) (t : Tag) (v : Vec X) : ℚ :=
  ∑ i, let m := if v ∈ O then input i t v else 0
       w i * (|(copies t : ℚ) - m| - m)

abbrev Entry (X : Type*) := Vec X × ℚ
abbrev Table (X : Type*) := Finset (Entry X)

def represents (O : Finset (Vec X)) (x y : Entry X) : Prop :=
  agrees O x.1 y.1 ∧ y.2 ≤ x.2

def summary (O : Finset (Vec X)) (s t : Table X) : Prop :=
  t ⊆ s ∧ ∀ x ∈ s, ∃ y ∈ t, represents O x y

noncomputable def fiber (O : Finset (Vec X)) (s : Table X)
    (k : Set X × Option (Vec X)) := s.filter fun z => signature O z.1 = k

noncomputable def winner (s : Table X) (h : s.Nonempty) : Entry X :=
  Classical.choose (s.exists_min_image Prod.snd h)

noncomputable def thin (O : Finset (Vec X)) (s : Table X) : Table X :=
  s.attach.image fun z => winner (fiber O s (signature O z.val.1))
    ⟨z.val, mem_filter.mpr ⟨z.property,rfl⟩⟩

inductive Link | fork | extend | arm

/-- A union of options, a branch or chain extension, or a gall with a
common hybrid subtree and two arms. -/
inductive Plan (X : Type*) where
  | nil
  | tip (label : X)
  | choice (a b : Plan X)
  | pair (kind : Link) (a b : Plan X)
  | gall (h a b : Plan X)

noncomputable def bill (p : Tag → Vec X → ℚ) (h : Vec X) (mode : Link)
    (u v : Vec X) : ℚ :=
  p .tree u + match mode with
    | .fork => p .tree v
    | .extend => 0
    | .arm => p .tree (h + (u + v))

noncomputable def joinPair (p : Tag → Vec X → ℚ) (h : Vec X) (mode : Link)
    (x y : Entry X) : Entry X :=
  (x.1 + y.1, x.2 + y.2 + bill p h mode x.1 y.1)

noncomputable def joinGall (p : Tag → Vec X → ℚ) (h x y : Entry X) : Entry X :=
  ((h.1 + h.1) + (x.1 + y.1), h.2 + x.2 + y.2 + p .tree h.1 + p .hybrid h.1)

def compatible (h u v : Vec X) : Prop := apart u v ∧ apart h (u + v)

noncomputable def combine (h : Vec X) (op : Entry X → Entry X → Entry X)
    (s t : Table X) : Table X :=
  ((s ×ˢ t).filter fun q => compatible h q.1.1 q.2.1).image fun q => op q.1 q.2

noncomputable def evaluate (p : Tag → Vec X → ℚ) (keep : Table X → Table X) :
    Plan X → Vec X → Table X
  | .nil, _ => {(0,0)}
  | .tip i, _ => {(fun j => if j = i then 1 else 0, 0)}
  | .choice a b, h => keep (evaluate p keep a h ∪ evaluate p keep b h)
  | .pair k a b, h =>
    keep (combine h (joinPair p h k) (evaluate p keep a 0) (evaluate p keep b h))
  | .gall r a b, _ =>
    keep ((evaluate p keep r 0).biUnion fun z =>
      combine z.1 (joinGall p z) (evaluate p keep a z.1) (evaluate p keep b z.1))

noncomputable def finalCost (p : Tag → Vec X → ℚ) (x : Entry X) := x.2 + p .root x.1

end EdgeMuConsensusDraft
