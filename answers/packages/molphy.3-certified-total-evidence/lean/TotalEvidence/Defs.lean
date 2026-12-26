import Mathlib

open scoped BigOperators
noncomputable section

namespace TotalEvidence

abbrev SignedOrder (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)

def orderWord {n : ℕ} (g : SignedOrder n) : Fin n → Fin n × Bool :=
  fun i => (g.1 i, g.2 i)

def reversedWord {n : ℕ} (g : SignedOrder n) (lo hi : Fin n) :
    Fin n → Fin n × Bool := fun i =>
  if h : lo.val ≤ i.val ∧ i.val ≤ hi.val then
    let j : Fin n := ⟨lo.val + hi.val - i.val, by have hhi := hi.isLt; omega⟩
    (g.1 j, !(g.2 j))
  else orderWord g i

def inversionMatrix (n : ℕ) : Matrix (SignedOrder (n + 1)) (SignedOrder (n + 1)) ℝ := by
  classical
  exact fun g h =>
    let intervals : Finset (Fin (n + 1) × Fin (n + 1)) :=
      Finset.univ.filter fun ij => ij.1 ≤ ij.2
    (∑ ij ∈ intervals,
      if reversedWord g ij.1 ij.2 = orderWord h then (1 : ℝ) else 0) /
      (intervals.card : ℝ)

def IsStochastic {G : Type*} [Fintype G] (A : Matrix G G ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 1

def IsDistribution {G : Type*} [Fintype G] (pi : G → ℝ) : Prop :=
  (∀ i, 0 ≤ pi i) ∧ ∑ i, pi i = 1

def term (mu : ℝ) (k : ℕ) : ℝ := mu ^ k / (k.factorial : ℝ)

def partialMass (mu : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), term mu k

def poissonRetained (mu : ℝ) (K : ℕ) : ℝ :=
  Real.exp (-mu) * partialMass mu K

def lowerMass (mu : ℝ) (K : ℕ) : ℝ :=
  partialMass mu K /
    (partialMass mu K + term mu (K + 1) / (1 - mu / ((K : ℝ) + 2)))

def fullKernel {G : Type*} [Fintype G] [DecidableEq G] (A : Matrix G G ℝ)
    (mu : ℝ) : Matrix G G ℝ :=
  fun g h => ∑' k : ℕ, Real.exp (-mu) * term mu k * (A ^ k) g h

def cutKernel {G : Type*} [Fintype G] [DecidableEq G] (A : Matrix G G ℝ)
    (mu : ℝ) (K : ℕ) : Matrix G G ℝ :=
  fun g h => (∑ k ∈ Finset.range (K + 1), term mu k * (A ^ k) g h) / partialMass mu K

inductive Tree (G E : Type*) where
  | leaf (observed : G)
  | fork (leftEdge : E) (left : Tree G E) (rightEdge : E) (right : Tree G E)

def Tree.edges {G E : Type*} : Tree G E → List E
  | .leaf _ => []
  | .fork e l f r => e :: f :: (l.edges ++ r.edges)

def conditional {G E : Type*} [Fintype G] [DecidableEq G]
    (kernel : E → Matrix G G ℝ) : Tree G E → G → ℝ
  | .leaf observed => fun g => if g = observed then 1 else 0
  | .fork e l f r => fun g =>
    (∑ x, kernel e g x * conditional kernel l x) *
    (∑ y, kernel f g y * conditional kernel r y)

def likelihood {G E : Type*} [Fintype G] [DecidableEq G] (pi : G → ℝ)
    (kernel : E → Matrix G G ℝ) (tree : Tree G E) : ℝ :=
  ∑ g, pi g * conditional kernel tree g

def countMass {G E : Type*} (mu : E → ℝ) (cut : E → ℕ) (tree : Tree G E) : ℝ :=
  (tree.edges.map fun e => lowerMass (mu e) (cut e)).prod

def cutValid {G E : Type*} (mu : E → ℝ) (cut : E → ℕ) (tree : Tree G E) : Prop :=
  ∀ e ∈ tree.edges, 0 ≤ mu e ∧ mu e < (cut e : ℝ) + 2

def orderScore {G E : Type*} [Fintype G] [DecidableEq G] (A : Matrix G G ℝ)
    (pi : G → ℝ) (mu : E → ℝ) (tree : Tree G E) : ℝ :=
  likelihood pi (fun e => fullKernel A (mu e)) tree

def truncatedScore {G E : Type*} [Fintype G] [DecidableEq G] (A : Matrix G G ℝ)
    (pi : G → ℝ) (mu : E → ℝ) (cut : E → ℕ) (tree : Tree G E) : ℝ :=
  likelihood pi (fun e => cutKernel A (mu e) (cut e)) tree

def totalLower (seqLo a b : ℝ) : ℝ := seqLo * a * b

def totalUpper (seqHi a b : ℝ) : ℝ := seqHi * (1 - a * (1 - b))

end TotalEvidence
