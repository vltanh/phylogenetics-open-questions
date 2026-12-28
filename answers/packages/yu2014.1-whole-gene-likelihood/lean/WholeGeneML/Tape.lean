module

public import WholeGeneML.Learning

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

inductive Gate (P R : Type) where
  | num (k : ℕ)
  | add (i j : R)
  | mul (i j : R)
  | div (i : R) (k : ℕ)
  | branch (p : P) (i j : R)

abbrev Tape (P R : Type) := List (R × Gate P R)

structure Sens (P R : Type) where
  reg : R → ℝ
  success : P → ℝ
  failure : P → ℝ

variable {P R : Type}

def Gate.read (σ : R → Circuit P) : Gate P R → Circuit P
  | .num k => .num k
  | .add i j => .plus (σ i) (σ j)
  | .mul i j => .times (σ i) (σ j)
  | .div i k => .div (σ i) k
  | .branch p i j => .draw p (σ i) (σ j)

def Gate.calculate (x : P → ℝ) (z : R → ℝ) : Gate P R → ℝ
  | .num k => k
  | .add i j => z i + z j
  | .mul i j => z i * z j
  | .div i k => z i / k
  | .branch p i j => x p * z i + (1-x p) * z j

def Sens.seed (i : R) : Sens P R := ⟨pulse i, fun _ => 0, fun _ => 0⟩

def Sens.clear (s : Sens P R) (i : R) : Sens P R :=
  {s with reg := Function.update s.reg i 0}

def Sens.incr (s : Sens P R) (i : R) (w : ℝ) : Sens P R :=
  {s with reg := fun j => s.reg j + pulse i j*w}

def Sens.emit (s : Sens P R) (p : P) (u v : ℝ) : Sens P R :=
  {s with success := fun j => s.success j + pulse p j*u
          failure := fun j => s.failure j + pulse p j*v}

def Gate.pull (x : P → ℝ) (z : R → ℝ) (s : Sens P R) (w : ℝ) : Gate P R → Sens P R
  | .num _ => s
  | .add i j => (s.incr i w).incr j w
  | .mul i j => (s.incr i (w*z j)).incr j (w*z i)
  | .div i k => s.incr i (w/k)
  | .branch p i j => ((s.incr i (w*x p)).incr j (w*(1-x p))).emit p
    (w*x p*z i) (w*(1-x p)*z j)

def run : Tape P R → (R → Circuit P) → R → Circuit P
  | [], σ => σ
  | (i,u)::t, σ => run t (Function.update σ i (u.read σ))

def forward (x : P → ℝ) : Tape P R → (R → ℝ) → R → ℝ
  | [], z => z
  | (i,u)::t, z => forward x t (Function.update z i (u.calculate x z))

def backward (x : P → ℝ) : Tape P R → (R → ℝ) → Sens P R → Sens P R
  | [], _, a => a
  | (i,u)::t, z, a =>
    let r := backward x t (Function.update z i (u.calculate x z)) a
    u.pull x z (r.clear i) (r.reg i)

def pair [Fintype R] [Fintype P] (σ : R → Circuit P) (x f g : P → ℝ) (s : Sens P R) :=
  (∑ i, s.reg i * signal x f g (σ i)) +
    ∑ j, (s.success j * f j + s.failure j * g j)

def result (t : Tape P R) (i : R) := run t (fun _ => .num 0) i

def sweep (t : Tape P R) (x : P → ℝ) (i : R) := backward x t (fun _ => 0) (Sens.seed i)

end
end WholeGeneML
