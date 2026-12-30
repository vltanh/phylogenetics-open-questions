module

public import CoopMinimumFaces.Defs

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Filling

abbrev Support := ℤ → ℤ → Prop
abbrev Table := ℤ → ℤ → ℕ

/-- Strictly nested chords around p, strictly within the given ends. -/
inductive Pack (S : Support) (p : ℤ) : ℤ → ℤ → ℕ → Prop
| nil {lo hi} : Pack S p lo hi 0
| cons {lo hi a b k} : lo < a → a < p → p < b → b < hi → S a b →
    Pack S p a b k → Pack S p lo hi (k + 1)

/-- Lower distance constraints from disjoint, noncrossing separators. -/
def Safe (m : ℤ) (S : Support) (D : Table) : Prop :=
  ∀ ⦃i j t : ℤ⦄ ⦃k l : ℕ⦄, 0 ≤ i → i ≤ t → t < j → j ≤ m →
    Pack S i (-1) (t + 1) k → Pack S j t (m + 1) l → k + l + 1 ≤ D i j

/-- Boundary data when a triangle exposes a vertex after m. -/
structure Geometry (m : ℤ) (D : Table) (h : ℤ → ℕ) : Prop where
  pos : ∀ ⦃i⦄, 0 ≤ i → i ≤ m → 1 ≤ h i
  left : ∀ ⦃i⦄, 0 < i → i ≤ m → D 0 i ≤ 1 + h i
  right : ∀ ⦃i⦄, 0 ≤ i → i < m → D i m ≤ h i + 1
  through : ∀ ⦃i j⦄, 0 ≤ i → i < j → j ≤ m → D i j ≤ h i + h j
  cross₁ : ∀ ⦃i p j⦄, 0 ≤ i → i < p → p < j → j ≤ m →
    D i p + h j ≤ D i j + h p
  cross₂ : ∀ ⦃i p j⦄, 0 ≤ i → i < p → p < j → j ≤ m →
    h i + D p j ≤ D i j + h p

structure Cap (m : ℤ) (S : Support) (D : Table) (h : ℤ → ℕ) : Prop extends Geometry m D h where
  size : 1 ≤ m
  support : ∀ ⦃a b⦄, S a b → 0 ≤ a ∧ a < b ∧ b ≤ m ∧ (a ≠ 0 ∨ b ≠ m)
  safe : Safe m S D

def Chosen (S : Support) (h : ℤ → ℕ) (a b : ℤ) : Prop :=
  S a b ∧ ∃ p k, a < p ∧ p < b ∧ Pack S p a b k ∧ h p = k + 1

def Stay (S : Support) (h : ℤ → ℕ) : Support := fun a b => S a b ∧ ¬Chosen S h a b

def Branch (S : Support) (h : ℤ → ℕ) (a : ℤ) : Prop :=
  ∃ b, Chosen S h a b ∨ Chosen S h b a

def Expose (m : ℤ) (S : Support) (h : ℤ → ℕ) : Support :=
  fun a b => Stay S h a b ∨ (Branch S h a ∧ b = m + 1)

def Appended (m : ℤ) (D : Table) (h : ℤ → ℕ) : Table :=
  fun i j => if j = m + 1 then h i else D i j

def band (i j : ℤ) : ℤ → Bool := fun a => decide (i ≤ a ∧ a ≤ j)

def BandColor (m : ℤ) (f : ℤ → Bool) : Prop :=
  ∃ i j e, ∀ a, 0 ≤ a → a ≤ m → f a = (band i j a ^^ e)

def switch (f : ℤ → Bool) (a b : ℤ) : ℕ := if f a = f b then 0 else 1

def spread (m : ℤ) (S : Support) (h : ℤ → ℕ) (f : ℤ → Bool) (a b : ℤ) : ℕ :=
  if Chosen S h a b then switch f a (m + 1) + switch f (m + 1) b else switch f a b

def TwoBands (m : ℤ) (S : Support) (h : ℤ → ℕ) (f : ℤ → Bool) : Prop :=
  ∃ u v, BandColor (m+1) u ∧ BandColor (m+1) v ∧
    (∀ a, 0 ≤ a → a ≤ m → f a = (u a ^^ v a)) ∧
    ∀ a b, S a b → spread m S h u a b + spread m S h v a b = switch f a b

abbrev Marks := ℤ → ℕ
abbrev Links := ℕ → ℕ → Prop
abbrev Region := Set ℕ
abbrev Road := List (ℕ × ℕ)
abbrev Family := ℤ → ℤ → Road

def Bounded (m : ℤ) (S : Support) : Prop :=
  ∀ ⦃a b⦄, S a b → 0 ≤ a ∧ a < b ∧ b ≤ m

/-- A shelling with numerical labels on its boundary pairs. -/
inductive Plan (E : Links) : ℤ → Marks → Region → Table → Prop
| base {L A D} : L 0 ≠ L 1 → L 0 ∈ A → L 1 ∈ A →
    E (L 0) (L 1) → Plan E 1 L A D
| divide {m i L A B D} : 0 < i → i < m → E (L 0) (L m) →
    (∀ z, z ∈ A → z ∈ B → z = L i) → D 0 i = 1 → D i m = 1 →
    Plan E i L A D →
    Plan E (m-i) (fun z => L (i+z)) B (fun a b => D (i+a) (i+b)) →
    Plan E m L (A ∪ B) D
| peel {m L L' A D D' h} : 1 ≤ m → E (L 0) (L m) →
    (∀ i, 0 ≤ i → i ≤ m → L' i = L i) →
    (∀ i j, 0 ≤ i → i < j → j ≤ m → D i j ≤ D' i j) →
    Geometry m D' h → Plan E (m+1) L' A (Appended m D' h) →
    Plan E m L A D

/-- Lists record edge uses. Reversal does not affect a cut cost. -/
inductive Uses (E : Links) (A : Region) : ℕ → ℕ → Road → Prop
| edge {u v} : u ∈ A → v ∈ A → E u v → Uses E A u v [(u,v)]
| reverse {u v p} : Uses E A u v p → Uses E A v u p
| glue {u v w p q} : Uses E A u v p → Uses E A v w q → Uses E A u w (p ++ q)

def changes (c : ℕ → Bool) (p : Road) : ℕ :=
  (p.map fun e => if c e.1 = c e.2 then 0 else 1).sum

def Traces (m : ℤ) (L : Marks) (f : ℤ → Bool) (u : ℕ → Bool) : Prop :=
  ∀ i, 0 ≤ i → i ≤ m → u (L i) = f i

def Fits (S : Support) (f : ℤ → Bool) (P : Family) (u : ℕ → Bool) : Prop :=
  ∀ ⦃a b⦄, S a b → changes u (P a b) = switch f a b

def Tight (E : Links) (A : Region) (m : ℤ) (L : Marks) (S : Support) : Prop :=
  ∃ P : Family,
    (∀ ⦃a b⦄, S a b → Uses E A (L a) (L b) (P a b)) ∧
    ∀ f, BandColor m f → ∃ u, Traces m L f u ∧ Fits S f P u

abbrev Demands := Finset (ℤ × ℤ)
abbrev Prices := ℤ × ℤ → ℚ

def demanded (W : Demands) : Support := fun a b => (a,b) ∈ W
def allowed (W : Demands) (w : Prices) : Prop := ∀ s ∈ W, 0 ≤ w s
def arc (s : ℤ × ℤ) (i : ℕ) : Bool := decide (s.1 < i ∧ (i : ℤ) ≤ s.2)

def metric (W : Demands) (w : Prices) : MetricTable :=
  fun i j => ∑ s ∈ W, if arc s i = arc s j then 0 else w s

def sortPair (x y : ℕ) := (min x y, max x y)
def tag (e : WeightedEdge) := sortPair e.left e.right

def links (g : PlaneMap) : Links := fun x y => sortPair x y ∈ g.edges.map tag
def marks (g : PlaneMap) : Marks := fun i => taxon g i.toNat
def last (g : PlaneMap) : ℤ := (g.terminals.length : ℤ) - 1

def copies (r : Road) (t : ℕ × ℕ) : ℕ :=
  (r.map fun e => sortPair e.1 e.2).count t

def loaded (g : PlaneMap) (W : Demands) (w : Prices) (P : Family) : PlaneMap :=
  {g with edges := g.edges.map fun e =>
    {e with weight := ∑ s ∈ W, w s * (copies (P s.1 s.2) (tag e) : ℚ)}}

/-- Supermodularity on an ordered rectangle. -/
def Monge {α β : Type} [LinearOrder α] [LinearOrder β] (H : α → β → ℤ) : Prop :=
  ∀ ⦃a c b d⦄, a ≤ c → b ≤ d → H a d + H c b ≤ H a b + H c d

def Envelope {α β : Type} (δ : α → β → ℤ) (p : α → ℤ) (H : β → ℤ) : Prop :=
  (∀ a b, δ a b ≤ p a + H b) ∧ ∀ b, ∃ a, δ a b = p a + H b

def DoubleEnvelope {α β : Type} (δ : α → α → ℤ) (p : β → α → ℤ) (Q : β → β → ℤ) : Prop :=
  (∀ x y a b, δ a b ≤ p x a + p y b + Q x y) ∧
    ∀ x y, ∃ a b, δ a b = p x a + p y b + Q x y

/-- The comparison involving the nested pairing, with repetitions allowed. -/
def Nested {α : Type} [LinearOrder α] (δ : α → α → ℤ) : Prop :=
  ∀ ⦃a c d b⦄, a ≤ c → c ≤ d → d ≤ b → δ a b + δ c d ≤ δ a d + δ c b

end Filling

end
end CoopMinimumFaces
