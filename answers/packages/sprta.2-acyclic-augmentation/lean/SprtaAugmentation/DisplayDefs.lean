module

public import SprtaAugmentation.Defs

@[expose] public section

namespace SprtaAugmentation

/-- An ordered binary backbone. Branches take the label at their lower end.
Head and tail lists on an incoming branch run from root to tip. -/
inductive Tree (A E : Type*) where
  | tip (x : A) (heads tails : List E)
  | fork (x : A) (heads tails : List E) (l r : Tree A E)

/-- A pruned rooted topology with the empty tree allowed. -/
inductive View (A : Type*) where
  | empty
  | leaf (x : A)
  | pair (l r : View A)

variable {A E : Type*}

def combine : View A → View A → View A
  | .empty, b => b
  | a, .empty => a
  | a, b => .pair a b

def Tree.plain : Tree A E → View A
  | .tip x _ _ => .leaf x
  | .fork _ _ _ l r => combine l.plain r.plain

def Tree.first : Tree A E → A
  | .tip x _ _ => x
  | .fork _ _ _ l _ => l.first

def Tree.leaves : Tree A E → List A
  | .tip x _ _ => [x]
  | .fork _ _ _ l r => l.leaves ++ r.leaves

def Tree.forks : Tree A E → List A
  | .tip _ _ _ => []
  | .fork x _ _ l r => x :: (l.forks ++ r.forks)

def Tree.inputs : Tree A E → List E
  | .tip _ h _ => h
  | .fork _ h _ l r => h ++ l.inputs ++ r.inputs

def Tree.outputs : Tree A E → List E
  | .tip _ _ s => s
  | .fork _ _ s l r => s ++ l.outputs ++ r.outputs

/-- Successive binary merges on the way to a moved clade, read backwards.
The first component goes to the old parent. The other outputs go to tails. -/
def merges (on : E → Bool) (v : View A) :
    List E → View A × List (E × View A)
  | [] => (v, [])
  | e :: es =>
    let a := merges on v es
    if on e then (.empty, (e, a.1) :: a.2)
    else (a.1, (e, .empty) :: a.2)

def send (on : E → Bool) (v : View A) (h : List E) : List (E × View A) :=
  h.map (fun e => (e, if on e then v else .empty))

def Tree.parcels (on : E → Bool) : Tree A E → List (E × View A)
  | .tip x h _ => send on (.leaf x) h
  | .fork _ h _ l r => send on (combine l.plain r.plain) h ++
      l.parcels on ++ r.parcels on

def fetch [DecidableEq E] (a : List (E × View A)) (e : E) : View A :=
  match a with
  | [] => .empty
  | (i, v) :: xs => if e = i then v else fetch xs e

def splits (loads : E → View A) (s : List E) (v : View A) : View A :=
  s.foldr (fun e w => combine w (loads e)) v

/-- The leftmost wire and the proposal feeds of a lower subtree. The upper
continuation takes the actual leftmost input and the global proposal loads. -/
structure Flow (A E : Type*) where
  lead : View A
  feeds : List (E × View A)
  upper : View A → (E → View A) → View A

/-- An auxiliary merge for a right child chooses the lower split exactly
when inside a subtree collected for a selected move. -/
def Tree.route (on : E → Bool) : Bool → Tree A E → Flow A E
  | _, .tip x h s =>
    let c := merges on (.leaf x) h
    ⟨c.1, c.2, fun v loads => splits loads s v⟩
  | inside, .fork _ h s l r =>
    let joined := inside || h.any on
    let a := l.route on joined
    let b := r.route on joined
    let c := merges on (combine a.lead (if joined then b.lead else .empty)) h
    ⟨c.1, c.2 ++ a.feeds ++ b.feeds, fun v loads =>
      splits loads s (combine (a.upper v loads)
        (b.upper (if joined then .empty else b.lead) loads))⟩

def Tree.display [DecidableEq E] (on : E → Bool) (t : Tree A E) : View A :=
  let a := t.route on false
  a.upper a.lead (fetch a.feeds)

/-- Cut whole clades at their incoming branches. Regraft on surviving
branches, working up each tail list from its bottom end. -/
def Tree.regraft (on : E → Bool) (loads : E → View A) : Tree A E → View A
  | .tip x h s => if h.any on then .empty else splits loads s (.leaf x)
  | .fork _ h s l r => if h.any on then .empty else
      splits loads s (combine (l.regraft on loads) (r.regraft on loads))

def Tree.spr [DecidableEq E] (on : E → Bool) (t : Tree A E) : View A :=
  t.regraft on (fetch (t.parcels on))

/-- No selected clades overlap. Every selected destination is outside
their union. The flag records capture by a strict ancestor. -/
def localOK (on : E → Bool) (inside : Bool) (h s : List E) : Prop :=
  (h.filter on).length ≤ 1 ∧
  (inside = true → h.any on = false) ∧
  ((inside || h.any on) = true → s.any on = false)

def Tree.compatible (on : E → Bool) : Bool → Tree A E → Prop
  | inside, .tip _ h s => localOK on inside h s
  | inside, .fork _ h s l r => localOK on inside h s ∧
    l.compatible on (inside || h.any on) ∧ r.compatible on (inside || h.any on)

def Tree.legal (e : E) : Tree A E → Prop
  | .tip _ h s => (e ∈ h → e ∉ s)
  | .fork _ h s l r => (e ∈ h → e ∉ s ++ l.outputs ++ r.outputs) ∧
      l.legal e ∧ r.legal e

def singleMove [DecidableEq E] (e : E) (i : E) : Bool := decide (i = e)

def WellRouted (on : E → Bool) (inside : Bool) (t : Tree A E) : Prop :=
  let a := t.route on inside
  a.feeds = t.parcels on ∧
  (inside = true → a.lead = t.plain) ∧
  ∀ loads : E → View A, (∀ e, on e = false → loads e = .empty) →
    a.upper (if inside then .empty else a.lead) loads =
      if inside then .empty else t.regraft on loads

end SprtaAugmentation
