module
public import FragmentLaw.Defs
@[expose] public noncomputable section
namespace FragmentLaw
open Finset Real Filter Topology
open scoped Classical Matrix

variable {A S : Type}

def outer (K : Matrix A A ℝ) (L : Matrix S S ℝ) : Matrix (A × S × A) (A × S × A) ℝ :=
  Matrix.of fun x y => K x.1 y.1 * L x.2.1 y.2.1 * K x.2.2 y.2.2

def rev (R : A → A) (T : S → S) (x : A × S × A) := (R x.2.2,T x.2.1,R x.1)

def wt (π : A → ℝ) (σ : S → ℝ) (x : A × S × A) := π x.1 * σ x.2.1 * π x.2.2

def hit (π : A → ℝ) (g : A → A → ℝ) (scale : ℝ) : Matrix A A ℝ :=
  Matrix.of fun i j => scale * g i j * π j

def runWeight (ρ r : ℝ) (n k : ℕ) := (1-ρ)*ρ^(k+1)*(1-r)^(k+1)*r^(n-k)

end FragmentLaw
