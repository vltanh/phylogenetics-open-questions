module
public import Mathlib
@[expose] public noncomputable section
namespace TrinetOrder
open Finset
open scoped Classical

abbrev Slot (B : Type*) := B × Fin 3

def edge {B : Type*} [LinearOrder B] (p q : Slot B) : Prop :=
  p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 + 1 = q.2

def nae (x y z : Bool) : Prop := ¬ (x = y ∧ y = z)

structure Formula (B V : Type*) where
  zero : V
  var : Slot B → V
  neg : Slot B → Bool
  base : V → Slot B
  positive : ∀ v, var (base v) = v ∧ neg (base v) = false
  seed : ∀ v, ∃ i, var ((base v).1, i) = zero

variable {B V : Type*}

def readLit (F : Formula B V) (x : V → Bool) (p : Slot B) : Bool :=
  xor (x (F.var p)) (F.neg p)

def models (F : Formula B V) (x : V → Bool) : Prop :=
  x F.zero = false ∧ ∀ b,
    nae (readLit F x (b,0)) (readLit F x (b,1)) (readLit F x (b,2))

structure Layout (B : Type*) where
  layer : Slot B → ℕ
  side : Slot B → Bool
  top : Slot B → ℕ
  bot : Slot B → ℕ

variable [LinearOrder B]

def directed (c : Slot B → Bool) (p q : Slot B) : Prop :=
  c p = c q ∧ edge p q

structure Fits (F : Formula B V) (d : Layout B) : Prop where
  pair : ∀ p, d.top p < d.bot p
  orient : d.side (F.base F.zero) = false
  link : ∀ p, d.layer p = d.layer (F.base (F.var p)) ∧
    d.side p = xor (d.side (F.base (F.var p))) (F.neg p)
  tree : ∀ p q, edge p q → d.layer p ≤ d.layer q ∧
    (d.layer p = d.layer q → d.side p = d.side q → d.bot p < d.top q)

def separated (d : Layout B) : Prop :=
  (∀ p q, d.layer p = d.layer q) ∧
  (∀ p q, p ≠ q → d.side p = d.side q →
    d.bot p < d.top q ∨ d.bot q < d.top p)

def view (d : Layout B) : (Slot B → Bool) × (Slot B → Slot B → Prop) :=
  (d.side, fun p q => d.side p = d.side q ∧ d.bot p < d.top q)

def rank [Fintype B] (c : Slot B → Bool) (p : Slot B) : ℕ :=
  #{q | directed c q p}

def pack [Fintype B] (c : Slot B → Bool) : Layout B :=
  ⟨fun _ => 0, c, fun p => 2 * rank c p, fun p => 2 * rank c p + 1⟩

structure Charge (A C T : Type*) where
  nl : ℕ
  nr : ℕ
  cap : nl + nr ≤ 3
  left : A → T
  right : C → T
  l0 : T
  r0 : T
  smallL : nl < 2 → ∀ a, left a = l0
  smallR : nr < 2 → ∀ b, right b = r0
  node : T → T → ℕ

variable {A C T : Type*}

def Charge.localCost (q : Charge A C T) : ℕ :=
  if q.nl < 2 ∧ q.nr < 2 then q.node q.l0 q.r0 else 0

def Charge.payL (q : Charge A C T) (a : A) : ℕ :=
  if 2 ≤ q.nl then q.node (q.left a) q.r0 else 0

def Charge.payR (q : Charge A C T) (b : C) : ℕ :=
  if 2 ≤ q.nr then q.node q.l0 (q.right b) else 0

def Winners (cost : A → ℕ) (v : ℕ) := {a // cost a = v}

def Exact (cost : A → ℕ) (v k : ℕ) : Prop :=
  (∀ a, v ≤ cost a) ∧ Nonempty (Winners cost v) ∧ Nat.card (Winners cost v) = k

def cutCost (x y : Bool) (z : Option Bool) (w : ℕ) : ℕ :=
  match z with
  | none => if x = y then 0 else 2*w
  | some b => (if x = y then 0 else w) + (if x = b then 0 else w) +
    (if y = b then 0 else w)

def together (x y : Bool) (z : Option Bool) : Prop :=
  x = y ∧ ∀ b, z = some b → x = b

end TrinetOrder
