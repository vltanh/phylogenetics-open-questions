module

public import FalseBridge.Defs

@[expose] public section

namespace FalseBridge

variable {X ι : Type*} [DecidableEq X]

/-- A row is a probability distribution on the matchings 01, 02 and 03. -/
def Legal (p : Law) : Prop :=
  0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 + p 1 + p 2 = 1

def incidence (A : Finset X) (a b : X) : ℚ :=
  if a ∈ A ∧ b ∉ A then 1 else 0

def crosses (A : Finset X) (a b : X) : ℚ :=
  incidence A a b + incidence A b a

def blockHits (A : Finset X) (q : Fin 4 → X) : ℚ :=
  (if q 0 ∈ A then 1 else 0) + (if q 1 ∈ A then 1 else 0) +
  (if q 2 ∈ A then 1 else 0) + (if q 3 ∈ A then 1 else 0)

def maximumRow (A : Finset X) (q : Fin 4 → X) : ℚ :=
  let k := blockHits A q
  if k = 2 then 8 else if k = 1 ∨ k = 3 then 4 else 0

def respects (A : Finset X) (q : Fin 4 → X) (p : Law) : Prop :=
  blockHits A q = 2 →
    ((q 0 ∈ A ↔ q 1 ∈ A) → p 0 = 1) ∧
    ((q 0 ∈ A ↔ q 2 ∈ A) → p 1 = 1) ∧
    ((q 0 ∈ A ↔ q 3 ∈ A) → p 2 = 1)

def edgeAtom (a b x y : X) : ℚ :=
  (if x = a then if y = b then 1 else 0 else 0) +
  (if x = b then if y = a then 1 else 0 else 0)

def rowScore (q : Fin 4 → X) (p : Law) (x y : X) : ℚ :=
  2 * ((1 - p 0) * (edgeAtom (q 0) (q 1) x y + edgeAtom (q 2) (q 3) x y) +
       (1 - p 1) * (edgeAtom (q 0) (q 2) x y + edgeAtom (q 1) (q 3) x y) +
       (1 - p 2) * (edgeAtom (q 0) (q 3) x y + edgeAtom (q 1) (q 2) x y))

def payment (A : Finset X) (q : Fin 4 → X) (p : Law) : ℚ :=
  2 * ((1 - p 0) * (crosses A (q 0) (q 1) + crosses A (q 2) (q 3)) +
       (1 - p 1) * (crosses A (q 0) (q 2) + crosses A (q 1) (q 3)) +
       (1 - p 2) * (crosses A (q 0) (q 3) + crosses A (q 1) (q 2)))

def cutSum [Fintype X] (A : Finset X) (D : X → X → ℚ) : ℚ :=
  ∑ x, ∑ y, incidence A x y * D x y

def matrix [Fintype ι] (q : ι → Fin 4 → X) (p : ι → Law) (x y : X) : ℚ :=
  ∑ i, rowScore (q i) (p i) x y

def saturated [Fintype X] [Fintype ι] (q : ι → Fin 4 → X) (D : X → X → ℚ)
    (A : Finset X) : Prop :=
  cutSum A D = ∑ i, maximumRow A (q i)

def anchored (q : ι → Fin 4 → X) (p : ι → Law) (r x y z : X) : Prop :=
  (∀ i, q i 0 = x → q i 1 = y → q i 2 = z → q i 3 = r → p i 0 = 1) ∧
  (∀ i, q i 0 = x → q i 1 = z → q i 2 = y → q i 3 = r → p i 1 = 1)

def pairClosed (P : X → X → X → Prop) (U A : Finset X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ z ∈ U, z ∉ A → P x y z

def exclusive (P : X → X → X → Prop) (U : Finset X) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → x ≠ z → y ≠ z → P x y z → ¬ P x z y

noncomputable section
open Classical

def grow (P : X → X → X → Prop) (U A : Finset X) : Finset X :=
  A ∪ U.filter (fun z => ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ P x y z)

def closeSteps (P : X → X → X → Prop) (U : Finset X) :
    ℕ → Finset X → Finset X
  | 0, A => A
  | n+1, A => closeSteps P U n (grow P U A)

def pairClosure (P : X → X → X → Prop) (U : Finset X) (x y : X) : Finset X :=
  closeSteps P U U.card {x,y}

end

end FalseBridge
