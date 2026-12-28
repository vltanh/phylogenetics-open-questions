module

public import WholeGeneML.Network

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {P : Type}

def Candidate.budget (c : Candidate P) :=
  (c.loci.map fun l => c.v * (l.n.choose 2 + l.n)).sum

def point (k : ℕ) (j : P → Fin (k+1)) := fun i => ((j i).val + 1 : ℝ)/(k+2:ℝ)

def fraction (k : ℕ) := ((k+1 : ℝ)/(k+2 : ℝ))

def covered (l u x : P → ℝ) := cube l ∧ cube u ∧ (∀ i, l i ≤ x i) ∧ (∀ i, x i ≤ u i)

def envelope (l u : P → ℝ) : Circuit P → ℝ
  | .num k => k
  | .plus a b => envelope l u a + envelope l u b
  | .times a b => envelope l u a * envelope l u b
  | .div a d => envelope l u a / d
  | .draw i a b =>
    max (choose (l i) (envelope l u a) (envelope l u b))
        (choose (u i) (envelope l u a) (envelope l u b))

end
end WholeGeneML
