import Mathlib

set_option autoImplicit false

noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace NNIParsimony

abbrev Poly := Polynomial ℤ

/-- The independence polynomial of a path, with activity `2*X`. -/
def pathPoly : ℕ → Poly
  | 0 => 1
  | 1 => 1 + 2 * Polynomial.X
  | n + 2 => pathPoly (n + 1) + 2 * Polynomial.X * pathPoly n

def pathCoeff (n j : ℕ) : ℤ :=
  (2 : ℤ) ^ j * ((n + 1 - j).choose j : ℤ)

def coeffGap (p : Poly) (j : ℕ) : ℤ := p.coeff (j + 1) - p.coeff j

def forestPoly : List ℕ → Poly
  | [] => 1
  | n :: ns => pathPoly n * forestPoly ns

def fibPoly : ℕ → Poly
  | 0 => 0
  | 1 => 1
  | n + 2 => pathPoly n

inductive Shade where
  | zero | one | both
  deriving DecidableEq, Fintype, Repr

def fitchShade : Shade → Shade → Shade
  | .zero, .zero => .zero
  | .one, .one => .one
  | .zero, .one => .both
  | .one, .zero => .both
  | .both, b => b
  | a, .both => a

def fitchBump : Shade → Shade → ℕ
  | .zero, .one => 1
  | .one, .zero => 1
  | _, _ => 0

structure Outcome where
  shade : Shade
  score : ℕ
  deriving DecidableEq, Repr

def joinOutcome (a b : Outcome) : Outcome :=
  ⟨fitchShade a.shade b.shade, a.score + b.score + fitchBump a.shade b.shade⟩

inductive BTree where
  | leaf
  | fork (left right : BTree)
  deriving DecidableEq, Repr

def BTree.leaves : BTree → ℕ
  | .leaf => 1
  | .fork l r => l.leaves + r.leaves

/-- One occurrence per binary leaf character; equal outcomes retain multiplicity. -/
def outcomes : BTree → List Outcome
  | .leaf => [⟨.zero, 0⟩, ⟨.one, 0⟩]
  | .fork l r => (outcomes l).flatMap fun a => (outcomes r).map (joinOutcome a)

@[ext] structure Profile where
  zero : Poly
  one : Poly
  both : Poly

def emptyProfile : Profile := ⟨0, 0, 0⟩

def plusProfile (a b : Profile) : Profile :=
  ⟨a.zero + b.zero, a.one + b.one, a.both + b.both⟩

def atomProfile (o : Outcome) : Profile :=
  match o.shade with
  | .zero => ⟨Polynomial.X ^ o.score, 0, 0⟩
  | .one => ⟨0, Polynomial.X ^ o.score, 0⟩
  | .both => ⟨0, 0, Polynomial.X ^ o.score⟩

def profile : List Outcome → Profile
  | [] => emptyProfile
  | o :: os => plusProfile (atomProfile o) (profile os)

def mixProfile (a b : Profile) : Profile :=
  ⟨a.zero * b.zero + a.zero * b.both + a.both * b.zero,
   a.one * b.one + a.one * b.both + a.both * b.one,
   Polynomial.X * (a.zero * b.one + a.one * b.zero) + a.both * b.both⟩

def rawGap (a b c d : Outcome) : Poly :=
  let old := joinOutcome (joinOutcome a b) (joinOutcome c d)
  let new := joinOutcome (joinOutcome a c) (joinOutcome b d)
  Polynomial.C ((new.score : ℤ) - (old.score : ℤ)) * Polynomial.X ^ old.score

def quadForm (a b c d : Profile) : Poly :=
  Polynomial.X * (a.zero * b.zero * c.one * d.one +
                  a.one * b.one * c.zero * d.zero) -
  Polynomial.X ^ 2 * (a.zero * b.one * c.zero * d.one +
                      a.one * b.zero * c.one * d.zero)

def sumFour (f : Outcome → Outcome → Outcome → Outcome → Poly)
    (as bs cs ds : List Outcome) : Poly :=
  (as.map fun a => (bs.map fun b => (cs.map fun c => (ds.map fun d =>
    f a b c d).sum).sum).sum).sum

/-- Coefficient k is the actual total Fitch-score difference on A_k of the old tree. -/
def nniGap (a b c d : BTree) : Poly :=
  sumFour rawGap (outcomes a) (outcomes b) (outcomes c) (outcomes d)

def pathSizes (a b c d : BTree) : List ℕ :=
  [a.leaves - 2, b.leaves - 2, c.leaves - 2, d.leaves - 2]

def singletonBranches (a b c d : BTree) : ℕ :=
  (if a.leaves = 1 then 1 else 0) + (if b.leaves = 1 then 1 else 0) +
  (if c.leaves = 1 then 1 else 0) + (if d.leaves = 1 then 1 else 0)

def caterpillar : ℕ → BTree
  | 0 => .leaf
  | n + 1 => .fork .leaf (caterpillar n)

def cherry : BTree := .fork .leaf .leaf

/-- Literal positions in the complete list of binary leaf assignments. -/
abbrev CharacterIndex (t : BTree) := Fin (outcomes t).length

/-- Actual recursively evaluated Fitch score of the indexed leaf assignment. -/
def characterScore (t : BTree) (i : CharacterIndex t) : ℕ :=
  ((outcomes t).get i).score

/-- The complete score generating polynomial; equal outcomes keep multiplicity. -/
def scoreGenerating (t : BTree) : Poly :=
  ∑ i : CharacterIndex t, Polynomial.X ^ characterScore t i

/-- Functional form of equality of the two finite score histograms. -/
def ScoreEquidistributed {α : Type*} [Fintype α] (f g : α → ℕ) : Prop :=
  ∀ h : ℕ → ℝ, (∑ i, h (f i)) = ∑ i, h (g i)

noncomputable def cumulativeGap {α : Type*} [Fintype α] (f g : α → ℕ) (k : ℕ) : ℝ :=
  ∑ i, if f i ≤ k then (g i : ℝ) - (f i : ℝ) else 0

def thresholdCrossings {α : Type*} [Fintype α] (f g : α → ℕ) (k : ℕ) : Finset α :=
  Finset.univ.filter (fun i => f i ≤ k ∧ k < g i)

noncomputable def weightedGap {α : Type*} [Fintype α] (f g : α → ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ i, w (f i) * ((g i : ℝ) - (f i : ℝ))

def spineOutcomes : List BTree → Shade → List Outcome
  | [], s => [⟨s, 0⟩]
  | b :: bs, s => (outcomes b).flatMap fun a =>
      (spineOutcomes bs s).map (joinOutcome a)

def endpointGenerating (bs : List BTree) (s t : Shade) : Poly :=
  ((spineOutcomes bs t).map fun o =>
    Polynomial.X ^ (joinOutcome ⟨s, 0⟩ o).score).sum

/-- Each literal assignment contributes +1 for equal endpoint states and -1
for different endpoint states, at its actual Fitch-score exponent. -/
def endpointCorrelation (bs : List BTree) : Poly :=
  endpointGenerating bs .zero .zero + endpointGenerating bs .one .one -
  endpointGenerating bs .zero .one - endpointGenerating bs .one .zero

def correlationSizes (bs : List BTree) : List ℕ :=
  bs.map (fun b => b.leaves - 1)

def separatedSpan (ns : List ℕ) : ℕ := ns.sum + ns.length - 1

end NNIParsimony
-- END SHARED DEFINITIONS

end
