module
public import MixtureRisk.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I]

def diag (x : X × X × X) := (x.1,x.2.1,x.1,x.2.2)

def smooth (m n δ s : ℝ) (x : X × X × X × X) :=
  ∑ z : X, wrong m n δ (z,x.2.1,x.2.2.2) * K (1-s) z x.1 * K (1-s) z x.2.2.1

def quartet (a b c d e : ℝ) (x : X × X × X × X) :=
  ∑ y : X, ∑ z : X, K a y x.1 * K b y x.2.1 * K e y z * K c z x.2.2.1 *
    K d z x.2.2.2 / q X

def generated (w a b c d e : I → ℝ) (x : X × X × X × X) :=
  mean w (fun i => quartet (a i) (b i) (c i) (d i) (e i) x)

def otherFit (Q : X × X × X × X → ℝ) :=
  separable (Q ∘ diag) (fun x => (x.1,x.2.1)) (fun x => (x.1,x.2.2)) (q X)

def attenuation (R : I → ℝ) (x : ℝ) := fun i => Real.exp (-R i*x)
def laplace (w R : I → ℝ) (x : ℝ) := mean w (attenuation R x)
def dist (w R : I → ℝ) (x : ℝ) := -Real.log (laplace w R x)

end MixtureRisk
