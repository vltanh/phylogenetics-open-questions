import TransversionCount.Defs

/-! Partial for the catalogue question; exact all-edge-rootings definitions.
These are direct probability-model definitions, not assumptions of the count. -/

noncomputable section
open scoped BigOperators

namespace TransversionCount
namespace Tree

/-- A rooted view with the exact leaf-coordinate bijection. The kernel identity
records preservation of the same named leaf observables under that bijection. -/
structure RootView (t : Tree) where
  shape : Tree
  relabel : t.Word ≃ shape.Word
  observation_eq : ∀ w x, shape.observation (relabel w) (relabel x) = t.observation w x

namespace RootView

def identity (t : Tree) : t.RootView where
  shape := t
  relabel := Equiv.refl _
  observation_eq := by intro w x; rfl

def swap (l r : Tree) : (Tree.fork l r).RootView where
  shape := .fork r l
  relabel := Equiv.prodComm _ _
  observation_eq := by intro w x; simp [Tree.observation, mul_comm]

def left (l r c : Tree) : (Tree.fork (Tree.fork l r) c).RootView where
  shape := .fork l (.fork r c)
  relabel := Equiv.prodAssoc _ _ _
  observation_eq := by intro w x; simp [Tree.observation, mul_assoc]

def right (l r c : Tree) : (Tree.fork (Tree.fork l r) c).RootView where
  shape := .fork r (.fork l c)
  relabel := {
    toFun := fun w => (w.1.2,(w.1.1,w.2))
    invFun := fun w => ((w.2.1,w.1),w.2.2)
    left_inv := by rintro ⟨⟨a,b⟩,c⟩; rfl
    right_inv := by rintro ⟨b,⟨a,c⟩⟩; rfl }
  observation_eq := by intro w x; simp [Tree.observation]; ring

def trans {t : Tree} (a : t.RootView) (b : a.shape.RootView) : t.RootView where
  shape := b.shape
  relabel := a.relabel.trans b.relabel
  observation_eq := by
    intro w x
    exact (b.observation_eq (a.relabel w) (a.relabel x)).trans (a.observation_eq w x)

end RootView

/-- Enumerate the attaching edge and every edge inside a planted component.
At a fork the root is moved into either child and the other child is joined
to the actual outside component. All coordinates are transported explicitly. -/
def edgeViews : (t c : Tree) → List ((Tree.fork t c).RootView)
  | .leaf, c => [RootView.identity (.fork .leaf c)]
  | .fork l r, c =>
      [RootView.identity (.fork (.fork l r) c)] ++
      (l.edgeViews (.fork r c)).map (fun v => (RootView.left l r c).trans v) ++
      (r.edgeViews (.fork l c)).map (fun v => (RootView.right l r c).trans v)

/-- Every edge rooting of the underlying unrooted tree. The reference edge
appears twice with opposite child order; duplication does not affect intersection.
The one-leaf tree uses its unique degenerate rooted view. -/
def rootViews : (t : Tree) → List t.RootView
  | .leaf => [RootView.identity .leaf]
  | .fork l r => l.edgeViews r ++
      (r.edgeViews l).map (fun v => (RootView.swap l r).trans v)

/-- Literal nucleotide-pattern relations common to all edge-rooted models. -/
def WeakInvariantSpace (t : Tree) : Submodule ℝ (t.Word → ℝ) where
  carrier := {f | ∀ v ∈ t.rootViews, ∀ d : v.shape.Decor Params,
    v.shape.allLabels Strict d → ∀ i : Letter,
      (∑ x, f x * v.shape.patternUnstem d (v.relabel x) i) = 0}
  zero_mem' := by intro v hv d hd i; simp
  add_mem' := by
    intro f g hf hg v hv d hd i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib,
      hf v hv d hd i, hg v hv d hd i, zero_add]
  smul_mem' := by
    intro a f hf v hv d hd i
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      hf v hv d hd i, mul_zero]

end Tree

/-- Eleven sufficient boundary states for the unknown-root intersection. -/
inductive Packet where
  | z | zy | zr | ze | zey | zer | za | e | r | y | f
  deriving DecidableEq, Fintype, Repr

namespace Packet

def kind : Packet → Kind
  | .e => .e
  | .r => .r
  | .y => .y
  | .f => .full
  | _ => .zero

def allows : Packet → Kind → Bool
  | _, .zero => true
  | .zy, .y => true
  | .zr, .r => true
  | .ze, .e => true
  | .zey, .e => true
  | .zey, .y => true
  | .zer, .e => true
  | .zer, .r => true
  | .za, _ => true
  | .r, .y => true
  | .y, .r => true
  | _, _ => false

def merge : Packet → Packet → Packet
  | .z, .z => .za
  | .z, .zy => .za
  | .z, .zr => .za
  | .z, .ze => .za
  | .z, .zey => .za
  | .z, .zer => .za
  | .z, .za => .za
  | .z, .e => .z
  | .z, .r => .zy
  | .z, .y => .zr
  | .z, .f => .z
  | .zy, .z => .za
  | .zy, .zy => .za
  | .zy, .zr => .za
  | .zy, .ze => .za
  | .zy, .zey => .za
  | .zy, .zer => .za
  | .zy, .za => .za
  | .zy, .e => .zy
  | .zy, .r => .zy
  | .zy, .y => .zer
  | .zy, .f => .z
  | .zr, .z => .za
  | .zr, .zy => .za
  | .zr, .zr => .za
  | .zr, .ze => .za
  | .zr, .zey => .za
  | .zr, .zer => .za
  | .zr, .za => .za
  | .zr, .e => .zr
  | .zr, .r => .zey
  | .zr, .y => .zr
  | .zr, .f => .z
  | .ze, .z => .za
  | .ze, .zy => .za
  | .ze, .zr => .za
  | .ze, .ze => .za
  | .ze, .zey => .za
  | .ze, .zer => .za
  | .ze, .za => .za
  | .ze, .e => .ze
  | .ze, .r => .zy
  | .ze, .y => .zr
  | .ze, .f => .z
  | .zey, .z => .za
  | .zey, .zy => .za
  | .zey, .zr => .za
  | .zey, .ze => .za
  | .zey, .zey => .za
  | .zey, .zer => .za
  | .zey, .za => .za
  | .zey, .e => .zey
  | .zey, .r => .zy
  | .zey, .y => .zer
  | .zey, .f => .z
  | .zer, .z => .za
  | .zer, .zy => .za
  | .zer, .zr => .za
  | .zer, .ze => .za
  | .zer, .zey => .za
  | .zer, .zer => .za
  | .zer, .za => .za
  | .zer, .e => .zer
  | .zer, .r => .zey
  | .zer, .y => .zr
  | .zer, .f => .z
  | .za, .z => .za
  | .za, .zy => .za
  | .za, .zr => .za
  | .za, .ze => .za
  | .za, .zey => .za
  | .za, .zer => .za
  | .za, .za => .za
  | .za, .e => .za
  | .za, .r => .za
  | .za, .y => .za
  | .za, .f => .za
  | .e, .z => .z
  | .e, .zy => .zy
  | .e, .zr => .zr
  | .e, .ze => .ze
  | .e, .zey => .zey
  | .e, .zer => .zer
  | .e, .za => .za
  | .e, .e => .e
  | .e, .r => .r
  | .e, .y => .y
  | .e, .f => .f
  | .r, .z => .zy
  | .r, .zy => .zy
  | .r, .zr => .zey
  | .r, .ze => .zy
  | .r, .zey => .zy
  | .r, .zer => .zey
  | .r, .za => .za
  | .r, .e => .r
  | .r, .r => .f
  | .r, .y => .ze
  | .r, .f => .f
  | .y, .z => .zr
  | .y, .zy => .zer
  | .y, .zr => .zr
  | .y, .ze => .zr
  | .y, .zey => .zer
  | .y, .zer => .zr
  | .y, .za => .za
  | .y, .e => .y
  | .y, .r => .ze
  | .y, .y => .f
  | .y, .f => .f
  | .f, .z => .z
  | .f, .zy => .z
  | .f, .zr => .z
  | .f, .ze => .z
  | .f, .zey => .z
  | .f, .zer => .z
  | .f, .za => .za
  | .f, .e => .f
  | .f, .r => .f
  | .f, .y => .f
  | .f, .f => .f

def ofLetter : Letter → Packet := ![.e,.f,.r,.y]

end Packet

namespace Tree

def packet : (t : Tree) → t.Word → Packet
  | .leaf, w => Packet.ofLetter w
  | .fork l r, w => Packet.merge (l.packet w.1) (r.packet w.2)

def weakWords (t : Tree) := {w : t.Word // (t.packet w).allows .e = true}
instance (t : Tree) : Fintype t.weakWords := inferInstanceAs
  (Fintype {w : t.Word // (t.packet w).allows .e = true})

def packetCount (t : Tree) (q : Packet) : ℕ := ∑ w : t.Word, if t.packet w = q then 1 else 0

def recursivePackets : Tree → Packet → ℕ
  | .leaf, q => ∑ w : Letter, if Packet.ofLetter w = q then 1 else 0
  | .fork l r, q => ∑ a : Packet, ∑ b : Packet,
      if Packet.merge a b = q then l.recursivePackets a * r.recursivePackets b else 0

def weakCount (t : Tree) : ℕ := ∑ q : Packet,
  if q.allows .e = true then t.recursivePackets q else 0

end Tree
end TransversionCount

namespace TransversionCount
namespace Packet

/-- The eleven-counter transfer for adjoining one leaf. -/
def leafStep (v : Packet → ℚ) : Packet → ℚ
  | .z => 2*v .z + v .zy + v .zr + v .ze + v .zey + v .zer
  | .zy => v .z + 2*v .zy + v .ze + v .zey
  | .zr => v .z + 2*v .zr + v .ze + v .zer
  | .ze => v .ze + v .r + v .y
  | .zey => v .zr + v .zey + v .zer
  | .zer => v .zy + v .zey + v .zer
  | .za => 4*v .za
  | .e => v .e
  | .r => v .e + v .r
  | .y => v .e + v .y
  | .f => v .e + 2*v .r + 2*v .y + 4*v .f

def caterpillarCounts (n : ℕ) : Packet → ℚ
  | .z => (2*(4:ℚ)^n - 9*(n:ℚ)^2 + 3*n - 2)/27
  | .zy | .zr => (4*(4:ℚ)^n + 9*(n:ℚ)^3 - 45*(n:ℚ)^2 + 24*n - 4)/81
  | .ze => (n:ℚ)*((n:ℚ)-1)
  | .zey | .zer => (2*(4:ℚ)^n - 9*(n:ℚ)^3 + 18*(n:ℚ)^2 - 15*n - 2)/81
  | .za => 0
  | .e => 1
  | .r | .y => n
  | .f => (7*(4:ℚ)^n - 12*n - 7)/9

end Packet

def weakCaterpillarClosed (n : ℕ) : ℚ :=
  ((4:ℚ)^(n+1) - 18*(n:ℚ)^3 + 117*(n:ℚ)^2 - 111*n - 4)/81

end TransversionCount
