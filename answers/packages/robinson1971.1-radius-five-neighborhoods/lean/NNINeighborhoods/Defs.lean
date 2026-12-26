import Mathlib

/-! The split complex models compatible nontrivial splits. The scaffold
equivalence supplies the hypotheses in the generic distance bounds. -/
namespace NNINeighborhoods

/-- A list retains multiplicity. Equal distances of different targets count
separately, while no target is counted twice in a component's input list. -/
noncomputable def costPolynomial (costs : List ℕ) : Polynomial ℕ :=
  (costs.map (fun c => Polynomial.X ^ c)).sum

def pairCosts (xs ys : List ℕ) : List ℕ :=
  xs.flatMap (fun x => ys.map (fun y => x + y))

def componentCosts : List (List ℕ) → List ℕ
  | [] => [0]
  | costs :: rest => pairCosts costs (componentCosts rest)

inductive WalkN {V : Type*} (R : V → V → Prop) : ℕ → V → V → Prop
  | refl (v : V) : WalkN R 0 v v
  | cons {u v w : V} {k : ℕ} : R u v → WalkN R k v w → WalkN R (k + 1) u w

def Coherent {E : Type*} [DecidableEq E] (C : E → E → Prop) (s : Finset E) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, C a b

def Complete {E : Type*} [DecidableEq E] (C : E → E → Prop) (s : Finset E) : Prop :=
  ∀ a, a ∉ s → ∃ b ∈ s, ¬ C a b

def FixedStep {V E : Type*} [DecidableEq E] (R : V → V → Prop)
    (f : V → Finset E) (shared : Finset E) (u v : V) : Prop :=
  R u v ∧ shared ⊆ f u ∧ shared ⊆ f v

/-- Distance certificates use nonnegative integer labels, a lower-bound
Lipschitz condition, and an actual descending edge at every positive label. -/
structure DistanceCertificate {V : Type*} (R : V → V → Prop) (origin : V)
    (label : V → ℕ) : Prop where
  zero : label origin = 0
  only_zero : ∀ v, label v = 0 → v = origin
  lipschitz : ∀ u v, R u v → label u ≤ label v + 1
  descent : ∀ v, label v ≠ 0 → ∃ w, R v w ∧ label w + 1 = label v

/-- A local shape's polynomial is its full-disagreement sphere histogram. -/
noncomputable def localPolynomial (i : ℕ) : Polynomial ℕ :=
  match i with
  | 0 => 1
  | 1 => 2 * Polynomial.X
  | 2 => 8 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3
  | 3 => 36 * Polynomial.X ^ 3 + 34 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 5
  | 4 => 24 * Polynomial.X ^ 3 + 44 * Polynomial.X ^ 4
  | 5 => 168 * Polynomial.X ^ 4 + 320 * Polynomial.X ^ 5
  | 6 => 112 * Polynomial.X ^ 4 + 304 * Polynomial.X ^ 5
  | 7 => 796 * Polynomial.X ^ 5
  | 8 => 528 * Polynomial.X ^ 5
  | 9 => 528 * Polynomial.X ^ 5
  | 10 => 384 * Polynomial.X ^ 5
  | _ => 0

def multiplicity (i : ℕ) : ℕ :=
  match i with
  | 0 => 1 | 1 => 3 | 2 => 15 | 3 => 90 | 4 => 15 | 5 => 630 | 6 => 315
  | 7 => 5040 | 8 => 2520 | 9 => 2520 | 10 => 315 | _ => 0

noncomputable def portPolynomial (d : ℕ) : Polynomial ℕ :=
  match d with
  | 3 => localPolynomial 0
  | 4 => multiplicity 1 * localPolynomial 1
  | 5 => multiplicity 2 * localPolynomial 2
  | 6 => multiplicity 3 * localPolynomial 3 + multiplicity 4 * localPolynomial 4
  | 7 => multiplicity 5 * localPolynomial 5 + multiplicity 6 * localPolynomial 6
  | 8 => multiplicity 7 * localPolynomial 7 + multiplicity 8 * localPolynomial 8 +
      multiplicity 9 * localPolynomial 9 + multiplicity 10 * localPolynomial 10
  | _ => 0

/-- The five entries are numbers of degree 4,5,6,7,8 scaffold vertices. -/
abbrev DegreeProfile := Fin 5 → ℕ

def excess (p : DegreeProfile) : ℕ := ∑ i, (i.val + 1) * p i

def consumed (p : DegreeProfile) : ℕ := ∑ i, (i.val + 2) * p i

def binaryVertices (n : ℕ) (p : DegreeProfile) : ℕ := n - 2 - consumed p

def internalVertices (n : ℕ) (p : DegreeProfile) : ℕ := binaryVertices n p + ∑ i, p i

def profileDenominator (n : ℕ) (p : DegreeProfile) : ℕ :=
  (binaryVertices n p).factorial * 2 ^ binaryVertices n p *
    ∏ i, (p i).factorial * ((i.val + 3).factorial) ^ p i

def scaffoldCount (n : ℕ) (p : DegreeProfile) : ℕ :=
  if consumed p ≤ n - 2 then
    (n + internalVertices n p - 2).factorial / profileDenominator n p
  else 0

noncomputable def profileDecoration (p : DegreeProfile) : Polynomial ℕ :=
  ∏ i, portPolynomial (i.val + 4) ^ p i

def profilesFive : Finset DegreeProfile :=
  (Fintype.piFinset (fun _ : Fin 5 => Finset.range 6)).filter (fun p => excess p ≤ 5)

noncomputable def pairPolynomial (n : ℕ) : Polynomial ℕ :=
  ∑ p ∈ profilesFive, scaffoldCount n p * profileDecoration p

end NNINeighborhoods
