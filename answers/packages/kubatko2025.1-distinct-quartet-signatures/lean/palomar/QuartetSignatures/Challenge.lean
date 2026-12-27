import Mathlib

/-! Shared definitions. A signature retains the identity (left/right path) of
every branching node and forgets the names of the chosen tips. Unary nodes are
suppressed. The sum tags below retain precisely those node identities. -/
namespace QuartetSignatures

inductive Tree where
  | tip
  | fork (left right : Tree)
  deriving DecidableEq, Repr

def Sig2 : Tree → Type
  | .tip => Empty
  | .fork l r => Sum (Sig2 l) (Sum (Sig2 r) Unit)

def Sig3 : Tree → Type
  | .tip => Empty
  | .fork l r => Sum (Sig3 l) (Sum (Sig3 r) (Sum (Sig2 l) (Sig2 r)))

def Sig4 : Tree → Type
  | .tip => Empty
  | .fork l r => Sum (Sig4 l)
      (Sum (Sig4 r) (Sum (Sig3 l) (Sum (Sig3 r) (Sig2 l × Sig2 r))))

noncomputable instance sig2Fintype (t : Tree) : Fintype (Sig2 t) := by
  induction t with
  | tip => exact inferInstanceAs (Fintype Empty)
  | fork l r ihl ihr =>
    letI : Fintype (Sig2 l) := ihl
    letI : Fintype (Sig2 r) := ihr
    exact inferInstanceAs (Fintype (Sum (Sig2 l) (Sum (Sig2 r) Unit)))

noncomputable instance sig3Fintype (t : Tree) : Fintype (Sig3 t) := by
  induction t with
  | tip => exact inferInstanceAs (Fintype Empty)
  | fork l r ihl ihr =>
    letI : Fintype (Sig3 l) := ihl
    letI : Fintype (Sig3 r) := ihr
    exact inferInstanceAs
      (Fintype (Sum (Sig3 l) (Sum (Sig3 r) (Sum (Sig2 l) (Sig2 r)))))

noncomputable instance sig4Fintype (t : Tree) : Fintype (Sig4 t) := by
  induction t with
  | tip => exact inferInstanceAs (Fintype Empty)
  | fork l r ihl ihr =>
    letI : Fintype (Sig4 l) := ihl
    letI : Fintype (Sig4 r) := ihr
    exact inferInstanceAs (Fintype (Sum (Sig4 l)
      (Sum (Sig4 r) (Sum (Sig3 l) (Sum (Sig3 r) (Sig2 l × Sig2 r))))))

def internalCount : Tree → ℕ
  | .tip => 0
  | .fork l r => internalCount l + internalCount r + 1

def tripleCount : Tree → ℕ
  | .tip => 0
  | .fork l r => tripleCount l + tripleCount r + internalCount l + internalCount r

def quartetCount : Tree → ℕ
  | .tip => 0
  | .fork l r => quartetCount l + quartetCount r + tripleCount l + tripleCount r +
      internalCount l * internalCount r

def depthSumAt : Tree → ℕ → ℕ
  | .tip, _ => 0
  | .fork l r, d => d + depthSumAt l (d + 1) + depthSumAt r (d + 1)

def depthPairsAt : Tree → ℕ → ℕ
  | .tip, _ => 0
  | .fork l r, d => d.choose 2 + depthPairsAt l (d + 1) + depthPairsAt r (d + 1)

def depthSum (t : Tree) : ℕ := depthSumAt t 0
def depthPairs (t : Tree) : ℕ := depthPairsAt t 0

/-- A subset of leaves, represented without leaf names. -/
def Choice : Tree → Type
  | .tip => Bool
  | .fork l r => Choice l × Choice r

def selectedSize : {t : Tree} → Choice t → ℕ
  | .tip, b => if (show Bool from b) then 1 else 0
  | .fork _ _, (a, b) => selectedSize a + selectedSize b

inductive Profile (t : Tree) where
  | zero
  | one
  | two (s : Sig2 t)
  | three (s : Sig3 t)
  | four (s : Sig4 t)
  | many

def profileSize {t : Tree} : Profile t → ℕ
  | .zero => 0
  | .one => 1
  | .two _ => 2
  | .three _ => 3
  | .four _ => 4
  | .many => 5

/-- Suppress unary nodes, retaining branching-node identities in the sum tags. -/
def merge {l r : Tree} : Profile l → Profile r → Profile (.fork l r)
  | .zero, .zero => .zero
  | .one, .zero => .one
  | .zero, .one => .one
  | .two s, .zero => .two (.inl s)
  | .zero, .two s => .two (.inr (.inl s))
  | .one, .one => .two (.inr (.inr ()))
  | .three s, .zero => .three (.inl s)
  | .zero, .three s => .three (.inr (.inl s))
  | .two s, .one => .three (.inr (.inr (.inl s)))
  | .one, .two s => .three (.inr (.inr (.inr s)))
  | .four s, .zero => .four (.inl s)
  | .zero, .four s => .four (.inr (.inl s))
  | .three s, .one => .four (.inr (.inr (.inl s)))
  | .one, .three s => .four (.inr (.inr (.inr (.inl s))))
  | .two s, .two u => .four (.inr (.inr (.inr (.inr (s, u)))))
  | _, _ => .many

def prune : {t : Tree} → Choice t → Profile t
  | .tip, b => if (show Bool from b) then .one else .zero
  | .fork _ _, (a, b) => merge (prune a) (prune b)

def emptyChoice : (t : Tree) → Choice t
  | .tip => false
  | .fork l r => (emptyChoice l, emptyChoice r)

def oneChoice : (t : Tree) → Choice t
  | .tip => true
  | .fork l r => (oneChoice l, emptyChoice r)

/-- A caterpillar with n internal nodes, hence n+1 tips. -/
def caterpillar : ℕ → Tree
  | 0 => .tip
  | n + 1 => .fork .tip (caterpillar n)

end QuartetSignatures

-- BEGIN CHALLENGE STATEMENTS

namespace QuartetSignaturesChallenge
open QuartetSignatures

theorem quartet_realization (t : Tree) (s : Sig4 t) :
    ∃ c : Choice t, selectedSize c = 4 ∧ prune c = .four s := by
  sorry

theorem quartet_classification {t : Tree} (c : Choice t) (hc : selectedSize c = 4) :
    ∃ s : Sig4 t, prune c = .four s := by
  sorry

theorem quartet_depth_formula (t : Tree) :
    Fintype.card (Sig4 t) + depthSum t = (internalCount t).choose 2 + depthPairs t := by
  sorry

theorem quartet_recursion (l r : Tree) :
    Fintype.card (Sig4 (.fork l r)) = Fintype.card (Sig4 l) + Fintype.card (Sig4 r) +
      Fintype.card (Sig3 l) + Fintype.card (Sig3 r) +
      Fintype.card (Sig2 l) * Fintype.card (Sig2 r) := by
  sorry

theorem quartet_upper_bound (t : Tree) :
    Fintype.card (Sig4 t) ≤ (internalCount t).choose 3 := by
  sorry

theorem caterpillar_quartets (n : ℕ) : Fintype.card (Sig4 (caterpillar n)) = n.choose 3 := by
  sorry

theorem four_slot_product {α β γ δ : Type*} (A : Finset α) (B : Finset β)
    (C : Finset γ) (D : Finset δ) (f : α → ℕ) (g : β → ℕ)
    (h : γ → ℕ) (k : δ → ℕ) :
    ((∑ a ∈ A, f a) * (∑ b ∈ B, g b)) * ((∑ c ∈ C, h c) * (∑ d ∈ D, k d)) =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, (f a * g b) * (h c * k d) := by
  sorry

end QuartetSignaturesChallenge
