module

public import SequenceML.Profile

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s v : ℕ} {P : Type}


structure Parameter (P : Type) where
  scale : ℚ
  range : scale ∈ Set.Ioc (0:ℚ) 1
  factors : List P

def Parameter.read (a : Parameter P) (x : P → ℝ) : ℝ :=
  a.scale * (a.factors.map x).prod

def Parameter.poly (a : Parameter P) : Poly P :=
  MvPolynomial.C a.scale * (a.factors.map MvPolynomial.X).prod

structure Candidate (P : Type) where
  nonroot : ℕ
  network : Network nonroot
  loci : List (Locus nonroot P)
  parameter : P → Parameter P

def Candidate.inputs (c : Candidate P) (x : P → ℝ) : P → ℝ := fun p => (c.parameter p).read x

def Candidate.trueScore (c : Candidate P) (x : P → ℝ) := joint c.network (c.inputs x) c.loci

def Candidate.program (c : Candidate P) : Poly P :=
  MvPolynomial.aeval (fun p => (c.parameter p).poly)
    (c.loci.map fun l => compressed c.network l.design l.atNode l.observed).prod

def Candidate.valid (c : Candidate P) (x : P → ℝ) :=
  ∀ l ∈ c.loci, allowed l.design (c.inputs x)

def cube (x : P → ℝ) := ∀ i, x i ∈ Set.Icc (0:ℝ) 1

def basis (a : P →₀ ℕ) (x : P → ℝ) := ∏ i ∈ a.support, x i ^ a i

def size (a : P →₀ ℕ) := ∑ i ∈ a.support, a i

def variation (p : Poly P) : ℝ :=
  ∑ a ∈ p.support, |(p.coeff a:ℝ)| * size a

def upper (p : Poly P) (l u : P → ℝ) : ℝ :=
  ∑ a ∈ p.support, (p.coeff a:ℝ) * (if 0 ≤ p.coeff a then basis a u else basis a l)

def lo (m : ℕ) (j : P → Fin (m+1)) : P → ℝ := fun i => (j i).val / ((m:ℝ)+1)

def hi (m : ℕ) (j : P → Fin (m+1)) : P → ℝ := fun i => ((j i).val+1) / ((m:ℝ)+1)

end
end SequenceML
