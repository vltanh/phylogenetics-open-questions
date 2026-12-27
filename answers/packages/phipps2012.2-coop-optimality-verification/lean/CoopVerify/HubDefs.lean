module

public import CoopVerify.DualDefs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

/-- An unoriented chord, recorded with the lesser gap coordinate first. -/
structure Chord where
  lo : ℕ
  hi : ℕ
  ordered : lo < hi

def Meet (p q : Chord) :=
  (p.lo ≤ q.lo ∧ q.lo ≤ p.hi ∧ p.hi ≤ q.hi) ∨
  (q.lo ≤ p.lo ∧ p.lo ≤ q.hi ∧ q.hi ≤ p.hi)

def Interlace (p q : Chord) :=
  (p.lo < q.lo ∧ q.lo < p.hi ∧ p.hi < q.hi) ∨
  (q.lo < p.lo ∧ p.lo < q.hi ∧ q.hi < p.hi)

def IncidentClique (A : Set Chord) := ∀ x ∈ A, ∀ y ∈ A, Meet x y

structure Event (S : Set Chord) where
  pair : Chord × Chord
  src : pair.1 ∈ S
  dst : pair.2 ∈ S
  hit : Interlace pair.1 pair.2

def Event.uses {S : Set Chord} (e : Event S) (x : Chord) := x = e.pair.1 ∨ x = e.pair.2

def Conflict {S : Set Chord} (e g : Event S) :=
  ∃ x y, e.uses x ∧ g.uses y ∧ ¬ Meet x y

def Paint (S : Set Chord) (k : ℕ) :=
  ∃ color : Event S → Fin k, ∀ e g, Conflict e g → color e ≠ color g

def Covers (S : Set Chord) (k : ℕ) :=
  ∃ A : Fin k → Set Chord,
   (∀ i, A i ⊆ S ∧ IncidentClique (A i)) ∧
   ∀ e : Event S, ∃ i, e.pair.1 ∈ A i ∧ e.pair.2 ∈ A i

structure Gates (A B : Set Chord) : Prop where
  left : IncidentClique A
  right : IncidentClique B
  maximalLeft : ∀ y ∈ B, (∀ p ∈ A, Meet p y) → y ∈ A
  maximalRight : ∀ x ∈ A, (∀ q ∈ B, Meet q x) → x ∈ B
  separate : ∀ p ∈ A \ B, ∀ q ∈ B \ A, ¬ Interlace p q

/-- Coordinates 0 and n denote the same end of a sector partition. -/
def ArcBits (n : ℕ) (c : ℕ → Bool) :=
  c 0 = c n ∧ ∀ i j k l, i ≤ j → j ≤ k → k ≤ l → l ≤ n →
    (c i = c k ∧ c j = c l) → c i = c j

def Same (c : ℕ → Bool) (p : Chord) := c p.lo = c p.hi

def SeamMeet (n : ℕ) (p q : Chord) :=
  Meet p q ∨ (p.lo = 0 ∧ q.hi = n) ∨ (q.lo = 0 ∧ p.hi = n)

def SectorClique (n : ℕ) (A : Set Chord) :=
  (∀ p ∈ A, p.hi ≤ n) ∧ ∀ p ∈ A, ∀ q ∈ A, SeamMeet n p q

/-- L and R use one hub each. Z uses both, with endpoints strictly inside the sectors. -/
structure StarPlan (n s : ℕ) (L R Z : Set Chord) : Prop where
  low : ∀ x ∈ L, x.hi ≤ s
  high : ∀ y ∈ R, s ≤ y.lo
  through : ∀ z ∈ Z, 0 < z.lo ∧ z.lo < s ∧ s < z.hi ∧ z.hi < n
  first : SectorClique n (L ∪ Z)
  last : SectorClique n (R ∪ Z)

def StarCheck (c : ℕ → Bool) (L R Z : Set Chord) (a b : Bool) :=
  (∀ x ∈ L, delta (c x.lo) a + delta a (c x.hi) = delta (c x.lo) (c x.hi)) ∧
  (∀ y ∈ R, delta (c y.lo) b + delta b (c y.hi) = delta (c y.lo) (c y.hi)) ∧
  ∀ z ∈ Z, delta (c z.lo) a + delta a b + delta b (c z.hi) = delta (c z.lo) (c z.hi)

variable {V E : Type}

def UsesVertex (H : Supply V E) (p : List E) (z : V) :=
  ∃ e ∈ p, z = (H.endpoints e).1 ∨ z = (H.endpoints e).2

def chordBit (p : Chord) (i : ℕ) := decide (p.lo ≤ i ∧ i ≤ p.hi)

/-- Only interval tests with endpoints at ends of a demand are needed for the obstruction. -/
structure DiskRoutes (H : Supply V E) (S : Set Chord) (k : ℕ) where
  gapAt : ℕ → V
  center : Fin k → V
  route : Chord → List E
  paths : ∀ p ∈ S, Journey H (gapAt p.lo) (route p) (gapAt p.hi)
  cuts : ∀ a ∈ S, ∃ c : V → Bool, ∀ p ∈ S,
     c (gapAt p.lo) = chordBit a p.lo ∧ c (gapAt p.hi) = chordBit a p.hi ∧
     H.changes c (route p) = delta (c (gapAt p.lo)) (c (gapAt p.hi))
  crossing : ∀ p ∈ S, ∀ q ∈ S, Interlace p q → ∃ i,
     UsesVertex H (route p) (center i) ∧ UsesVertex H (route q) (center i)

def NineSupport (gaps : Fin 12 → ℕ × ℕ) : Set Chord :=
  {e | ∃ i, gaps i = (e.lo,e.hi)}

end
end CoopVerify
