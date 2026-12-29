module

public import StarGuide.Defs
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
namespace StarGuide

noncomputable section

open Finset

open scoped Classical

variable {X J : Type} {t r : ℕ}

def selected [Fintype X] (f : X → Prop) : Finset X :=
  univ.filter f

def exactCover (a : X → J → Prop) : Prop :=
  ∃ take : J → Prop, ∀ x, ∃! j, take j ∧ a x j

def regularTriples [Fintype X] [Fintype J] (a : X → J → Prop) : Prop :=
  (∀ j, (selected fun x => a x j).card = 3) ∧
    (∀ x, (selected (a x)).card = 3)

def uniformCover [Fintype X] [Fintype J] (r : ℕ) (a : X → J → Prop) : Prop :=
  (∀ j, (selected fun x => a x j).card = r) ∧
    (∀ x, (selected (a x)).card ≤ 3)

abbrev Layers (r : ℕ) (X J : Type) := Fin r × (X ⊕ J × Fin (r - 3))
abbrev Sets (r : ℕ) (J : Type) := (Fin r × J) ⊕ J × Fin (r - 3)

def pad (r : ℕ) (a : X → J → Prop) : Layers r X J → Sets r J → Prop
  | (i, .inl x), .inl (i', j) => i = i' ∧ a x j
  | (_, .inl _), .inr _ => False
  | (i, .inr (j, _)), .inl (i', j') => i = i' ∧ j = j'
  | (_, .inr d), .inr d' => d = d'

abbrev Ends (r : ℕ) (X J : Type) := J ⊕ (X × Fin (r + 1))

def extend [Fintype J] (r : ℕ) (a : X → J → Prop) (x : X) : Ends r X J → Prop
  | .inl j => a x j
  | .inr (y, i) => x = y ∧ i.val < r + 1 - (selected (a x)).card

def fiber [Fintype X] (f : X → J) (j : J) : Finset X :=
  selected fun x => f x = j

structure Board (X J : Type) (t r : ℕ) where
  left : Vertex t r → X
  right : Vertex t r → J
  simple : ∀ v w, left v = left w → right v = right w → v = w

def represents (P : Board X J t r) (b : X → J → Prop) : Prop :=
  ∀ x j, b x j ↔ ∃ v, P.left v = x ∧ P.right v = j

def balanced (P : Board X J t r) : Prop :=
  (∀ x, (fiber P.left x).card = r + 1) ∧
    (∀ j, (fiber P.right j).card ≤ r) ∧
    (∀ x, ∃ v, P.left v = x ∧ (fiber P.right (P.right v)).card ≤ 1)

def rightCover (P : Board X J t r) : Prop :=
  ∃ take : J → Prop, (∀ j, take j → (fiber P.right j).card = r) ∧
    ∀ x, ∃! v, P.left v = x ∧ take (P.right v)

def touch (P : Board X J t r) (u v : Vertex t r) : Prop :=
  P.left u = P.left v ∨ P.right u = P.right v

def lineGraph (P : Board X J t r) : Graph t r where
  adj := fun x y => decide (x ≠ y ∧ touch P x y)
  symmetric := by
    intro x y
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq]
    simp only [touch, ne_eq, eq_comm (a := x) (b := y),
      eq_comm (a := P.left x) (b := P.left y), eq_comm (a := P.right x) (b := P.right y)]
  loopless := by
    intro x
    simp

def misses (G : Graph t r) (u : Vertex t r) :=
  selected (fun v => u ≠ v ∧ G.adj u v = false)

def sparse (G : Graph t r) : Prop :=
  ∀ u, r ≤ (misses G u).card

def owner (s : Equiv.Perm (Vertex t r)) (v : Vertex t r) := (s.symm v).1

def wholeRight (P : Board X J t r) (s : Equiv.Perm (Vertex t r)) (j : J) : Prop :=
  ∃ b, fiber (owner s) b = fiber P.right j

def rowsFor (P : Board X J t r) (take : J → Prop) :
    X ⊕ {j // take j} → Finset (Vertex t r)
  | .inl x => selected fun v => P.left v = x ∧ ¬ take (P.right v)
  | .inr j => fiber P.right j.val

structure Placement (X : Type) (n : ℕ) where
  width : ℕ
  col : X → Fin n → Fin width
  mono : ∀ x, StrictMono (col x)

variable {n : ℕ}

abbrev Words (X : Type) (n : ℕ) := X → Finset (Fin n)

abbrev packed (X : Type) (n : ℕ) : Placement X n where
  width := n
  col := fun _ => id
  mono := fun _ => strictMono_id

def occupied (A : Placement X n) (x : X) : Finset (Fin A.width) :=
  univ.image (A.col x)

def hits (A : Placement X n) (w : Words X n) (x : X) : Finset (Fin A.width) :=
  (w x).image (A.col x)

def bit (A : Placement X n) (w : Words X n) (x : X) (i : Fin A.width) : Option Bool :=
  if i ∈ occupied A x then some (decide (i ∈ hits A w x)) else none

def mismatches (A : Placement X n) (w : Words X n) (x y : X) : Finset (Fin A.width) :=
  selected (fun i => bit A w x i ≠ bit A w y i)

def unitCost (A : Placement X n) (w : Words X n) (x y : X) : ℤ :=
  (mismatches A w x y).card

def bitScore (p : Guide t r) (A : Placement (Node t r) n) (w : Words (Node t r) n) :=
  guideScore p (unitCost A w)

def bestBits (p : Guide t r) (A : Placement (Node t r) n) (w : Words (Node t r) n) : Prop :=
  ∀ q B, bitScore p A w ≤ bitScore q B w

def apart (d : ℕ) (w : Words X n) : Prop :=
  (∀ x, (w x).card ≤ d) ∧
    ∀ x y, ∀ i ∈ w x, ∀ j ∈ w y, i < j → i.val + d ≤ j.val

def ham (w : Words X n) (x y : X) : ℤ :=
  ((w x \ w y).card : ℤ) + (w y \ w x).card

def place (e : X ⊕ J ≃ Fin n) (u : X ⊕ J) : Fin (2 * n) :=
  ⟨2 * (e u).val, by have := (e u).isLt; omega⟩

def encode (P : Board X J t r) (e : X ⊕ J ≃ Fin n) : Words (Node t r) (2 * n)
  | none => ∅
  | some v => {place e (.inl (P.left v)), place e (.inr (P.right v))}

def binaryDistance (G : Graph t r) (x y : Node t r) : ℤ :=
  if x = y then 0 else 2 + 2 * missing G x y

def binaryBase (t r : ℕ) : ℤ :=
  4 * communicationWeight t r * leafCount t r + 2 * leafPairCount t r

def mark (p : Prop) : ℕ := if p then 1 else 0

abbrev blockCount (r : ℕ) (X J : Type) [Fintype X] [Fintype J] :=
  Fintype.card (X ⊕ J × Fin (r - 3)) * (r + 1)

abbrev slots (r : ℕ) (X J : Type) [Fintype X] [Fintype J] :=
  Fintype.card (Layers r X J ⊕ Ends r (Layers r X J) (Sets r J))

abbrev Instance (r : ℕ) (X J : Type) [Fintype X] [Fintype J] :=
  Board (Layers r X J) (Ends r (Layers r X J) (Sets r J)) (blockCount r X J) r

def rootEdge (P : Board X J t r) (x : X) (j : J) : Prop :=
  (fiber P.right j).card = r ∧ ¬ ∃ v, P.left v = x ∧ P.right v = j

def anchored (P : Board X J t r) (e : X ⊕ J ≃ Fin n) (x : X) (j : J) :
    Words (Node t r) (2 * n)
  | none => {place e (.inl x), place e (.inr j)}
  | some v => encode P e (some v)

def rootBase (t r : ℕ) : ℤ :=
  2 * communicationWeight t r * (4 * leafCount t r - 2 * (2 * (r : ℤ) + 1)) +
    2 * leafPairCount t r

def zeroSwap (p : Guide t r) := p.trans (Equiv.swap none (p none))

def ordinary [Fintype X] (A : Placement X n) (w : Words X n) :=
  ∑ x, ∑ y, unitCost A w x y

def distinctLight (w : Words X n) : Prop :=
  Function.Injective w ∧ ∀ x, (w x).card ≤ 1

def lightScore (p : Guide t r) (w : Words (Node t r) n) :=
  2 * leafCount t r * ((∑ x, ((w x).card : ℤ)) +
    (leafCount t r - r) * (w (p none)).card)

abbrev Panel (X σ : Type) := List (X → Option σ)

variable {σ : Type}

def raw (A : Panel X σ) (x : X) := A.filterMap fun a => a x

def panelCost (δ : Option σ → Option σ → ℤ) (A : Panel X σ) (u v : X) : ℤ :=
  (A.map (fun a => δ (a u) (a v))).sum

def agrees (δ : Option σ → Option σ → ℤ) (S : X → Prop) (A B : Panel X σ) : Prop :=
  (∀ x, S x → raw A x = raw B x) ∧
    ∀ x y, S x → S y → panelCost δ A x y = panelCost δ B x y

def piece (S : X → Prop) (a b : X → Option σ) (x : X) :=
  if S x then a x else b x

def side (c : X) (S : X → Prop) (x : X) := x = c ∨ ¬S x

def metricCost (δ : Option σ → Option σ → ℤ) : Prop :=
  (∀ x, δ x x = 0) ∧ (∀ x y, 0 ≤ δ x y) ∧ (∀ x y, δ x y = δ y x) ∧
    (∀ x y z, δ x z ≤ δ x y + δ y z)

end

end StarGuide
