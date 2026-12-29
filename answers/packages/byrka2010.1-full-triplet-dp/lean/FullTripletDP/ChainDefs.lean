module

public import FullTripletDP.Defs

@[expose] public section

namespace FullTripletDP

/-- The pair records leaf count and excess of a subtree below a bridge. -/
abbrev Bud := ℕ × ℕ
abbrev Arm := List Bud

def mass (xs : Arm) : ℕ := (xs.map Prod.fst).sum
def gains (xs : Arm) : ℕ := (xs.map Prod.snd).sum
def pairs (xs : Arm) : ℕ := pairMass (xs.map Prod.fst)
def leaves (s : ℕ) : Arm := List.replicate s (1, 0)

/-- Full-set excess contributed at a chain link. -/
def link (a b c d : ℕ) : ℕ :=
  d * (choose2 (a + b + c) + a * (b + c)) + c * (choose2 a + a * b)

structure LinkPlan where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def plans (n : ℕ) : Finset LinkPlan :=
  let r := Finset.range (n + 1)
  ((r ×ˢ r ×ˢ r ×ˢ r).image fun p =>
    LinkPlan.mk p.1 p.2.1 p.2.2.1 p.2.2.2).filter fun p =>
    p.a + p.b + p.c + p.d = n ∧ 0 < p.d ∧ p.d < n

noncomputable def best (n : ℕ) : ℕ :=
  (plans n).sup fun p =>
    link p.a p.b p.c p.d + if _h : p.d < n then best p.d else 0
termination_by n
decreasing_by omega

/-- A chain with a leaf or cherry at the bottom. -/
inductive Chain : ℕ → ℕ → Prop
  | leaf : Chain 1 0
  | cherry : Chain 2 0
  | step (a b c d t : ℕ) (spread : 2 ≤ a + b + c) (pos : 0 < d)
      (below : Chain d t) :
      Chain (a + b + c + d) (link a b c d + t)

/-- A top block and its bridge attachments in the arc and sink order of the probes. -/
inductive Block where
  | fork (p q : Bud)
  | gall (x y : Arm) (w : Bud)
  | la (u v x y z : Arm) (w : Bud)
  | ld (u v x y z : Arm) (w : Bud)
  | lc (u v x y z t : Arm) (p w : Bud)
  | lb (u v x y z t : Arm) (p w : Bud)

def Block.sides : Block → List Side
  | .fork p q => [⟨0, [p]⟩, ⟨1, [q]⟩]
  | .gall x y w => [⟨0, x⟩, ⟨1, y⟩, ⟨2, [w]⟩]
  | .la u v x y z w | .ld u v x y z w =>
      [⟨0, u⟩, ⟨1, v⟩, ⟨2, x⟩, ⟨3, y⟩, ⟨4, z⟩, ⟨5, [w]⟩]
  | .lc u v x y z t p w | .lb u v x y z t p w =>
      [⟨0, u⟩, ⟨1, v⟩, ⟨2, x⟩, ⟨3, y⟩, ⟨4, z⟩, ⟨5, t⟩, ⟨6, [p]⟩, ⟨7, [w]⟩]

def Block.index : Block → ℕ
  | .gall .. => 0
  | .la .. => 1
  | .ld .. => 2
  | .lc .. => 3
  | .lb .. => 4
  | .fork .. => 5

def tableAt (k : ℕ) : Multiplicities :=
  let t := (probes.map probeTable).getD k ([], [])
  ⟨fun i j => (t.1.getD i []).getD j 0,
   fun i j l => ((t.2.find? (fun e =>
      e.1 == i && e.2.1 == j && e.2.2.1 == l)).map
      (fun e => e.2.2.2)).getD 0⟩

def Block.occupied : Block → Prop
  | .gall x y _ | .ld _ _ x y _ _ => x ≠ [] ∨ y ≠ []
  | _ => True

def Block.size (g : Block) : ℕ := massTotal g.sides
def Block.excess (g : Block) : ℕ := extraCount (tableAt g.index) g.sides
def Block.children (g : Block) : Arm := g.sides.flatMap Side.children
def Block.valid (g : Block) : Prop :=
  g.occupied ∧ ∀ u ∈ g.children, 0 < u.1 ∧ u.1 < g.size

/-- Derivations on the binary generator catalogue with redundant unary blocks suppressed. -/
inductive LevelTwo : ℕ → ℕ → Prop
  | leaf : LevelTwo 1 0
  | graft (g : Block) (ok : g.valid)
      (sub : ∀ u ∈ g.children, LevelTwo u.1 u.2) : LevelTwo g.size g.excess

/-- A compressed block. The flag selects generator D in place of A. -/
structure Frame where
  useD : Bool
  x : Arm
  y : Arm
  z : Arm
  w : Bud

def Frame.bag (f : Frame) : Arm := f.x ++ f.y ++ f.z ++ [f.w]
def Frame.size (f : Frame) : ℕ := mass f.x + mass f.y + mass f.z + f.w.1

def mixed (m : Bool) (a b c d A B C : ℕ) : ℕ :=
  d * (A + B + C + a * b + a * c + b * c + a * b) + c * (A + a * b) +
    if m then c * B else d * a * c

def Frame.value (f : Frame) : ℕ :=
  gains f.x + gains f.y + gains f.z + f.w.2 +
    mixed f.useD (mass f.x) (mass f.y) (mass f.z) f.w.1
      (pairs f.x) (pairs f.y) (pairs f.z)

def Block.fold : Block → Frame
  | .fork p q => ⟨false, [p], [], [], q⟩
  | .gall x y w => ⟨false, x ++ y, [], [], w⟩
  | .la u v x y z w => ⟨false, u ++ v ++ x, y, z, w⟩
  | .ld u v x y z w => ⟨true, x, y, u ++ v ++ z, w⟩
  | .lc u v x y z t p w | .lb u v x y z t p w =>
      ⟨false, u ++ v ++ x ++ y ++ z ++ t, [], [p], w⟩

def settled (f : Frame) : Prop := ∀ u ∈ f.bag, u.1 ≤ f.w.1

def bounded (n : ℕ) (xs : Arm) : Prop :=
  ∀ u ∈ xs, 0 < u.1 ∧ u.1 < n ∧ u.2 ≤ best u.1


/-- Exact excess gained by the arc concatenations. -/
def Block.margin : Block → ℕ
  | .la u v _ y z w => (mass u + mass v) * w.1 * (mass y + mass z)
  | .ld u v x y _ _ => (mass u + mass v) *
      (pairs x + pairs y + mass x * mass y)
  | .lc _ _ x y z t p w =>
      (pairs t + pairs y) * p.1 + (pairs x + pairs z) * w.1
  | .lb u v x y z t p w =>
      (pairs t + pairs y) * p.1 + (pairs u + pairs v + pairs z) * w.1 +
      p.1 * w.1 * (mass t + mass u + mass v + mass y + mass z) +
      w.1 * ((mass u + mass v) * (mass t + mass x + mass y + mass z) + mass u * mass v)
  | _ => 0


def dLink (a b c d : ℕ) : ℕ :=
  d * (choose2 (a + b + c) + a * b) + c * choose2 (a + b)

def rim (m : Bool) (a b c d : ℕ) : ℕ :=
  if m then dLink a b c d else link a b c d


def within (x : Arm) : ℕ := (x.map (fun u => choose2 u.1)).sum
def Frame.arms (f : Frame) : Arm := f.x ++ f.y ++ f.z

def Frame.reserve (f : Frame) : ℕ :=
  mass f.z * (within f.x + if f.useD then within f.y else 0)

end FullTripletDP
