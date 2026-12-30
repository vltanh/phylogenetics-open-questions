module
public import JointNeutrality.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointNeutrality
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

def esWeight (n : I → ℕ) := ∏ i, ((n i : ℝ)⁻¹)

def prior (n : X → I → ℕ) (x : X) :=
  esWeight (n x) / ∑ y, esWeight (n y)

def parent (t : ℚ) (i : ℕ) := t^i / (i * (4 - (i : ℚ)))

def child (t : ℚ) (i j : ℕ) :=
  ((4 : ℕ).choose j : ℚ) * (t*i)^j * (4-(i:ℚ))^(4-j) / (t*i+4-i)^4

def serial (t : ℚ) (i j : ℕ) := parent t i * child t i j

def spatial (t : ℚ) (i j : ℕ) :=
  let term := fun k => parent t k * child t k i * child t k j
  term 1 + term 2 + term 3

def loci (t : ℚ) (i j : ℕ) :=
  (parent t i + parent t (4-i)) * (parent t j + parent t (4-j))

structure Mass where
  same : ℚ
  left : ℚ
  right : ℚ
  even : ℚ
  diff : ℚ
  deriving DecidableEq

def Mass.total (p : Mass) := p.same + p.left + p.right + p.even + p.diff

def cells (w : ℚ → ℕ → ℕ → ℚ) (t : ℚ) : Mass :=
  let a := w t 1 1 + w t 3 3
  let b := w t 1 2 + w t 3 2
  let c := w t 2 1 + w t 2 3
  let d := w t 2 2
  let e := w t 1 3 + w t 3 1
  let z := a+b+c+d+e
  ⟨a/z,b/z,c/z,d/z,e/z⟩

def wins (p q : Mass) : Prop :=
  1/20 < p.same ∧
  q.left * p.same < q.same * p.left ∧ q.right * p.same < q.same * p.right ∧
  q.even * p.same < q.same * p.even ∧ q.diff * p.same < q.same * p.diff

def both (p : Mass) := p.same + p.diff

def first (p : Mass) := both p + p.left
def second (p : Mass) := both p + p.right

def savings (p q : Mass) : Prop :=
  1/20 < both p ∧ q.left * both p < both q * p.left ∧
  q.right * both p < both q * p.right ∧ q.even * both p < both q * p.even ∧
  both q * first p > first q * both p ∧ both q * second p > second q * both p ∧
  first p < first q ∧ second p < second q

end JointNeutrality
