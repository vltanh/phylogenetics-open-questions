module

public import WholeGeneML.Core

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {P : Type}

def signal (x f g : P → ℝ) : Circuit P → ℝ
  | .num _ => 0
  | .plus A B => signal x f g A + signal x f g B
  | .times A B => signal x f g A * B.value x + A.value x * signal x f g B
  | .div A d => signal x f g A / d
  | .draw i A B => x i * (signal x f g A + A.value x * f i) +
    (1-x i) * (signal x f g B + B.value x * g i)

def pulse (i : P) := fun j => if i = j then (1:ℝ) else 0

def heads (C : Circuit P) (x : P → ℝ) (i : P) := signal x (pulse i) (fun _ => 0) C

def tails (C : Circuit P) (x : P → ℝ) (i : P) := signal x (fun _ => 0) (pulse i) C

def gain (C : Circuit P) (x y : P → ℝ) :=
  signal x (fun i => Real.log (y i / x i)) (fun i => Real.log ((1-y i) / (1-x i))) C

def update (C : Circuit P) (x : P → ℝ) (w : ℝ) (i : P) :=
  (heads C x i + w*x i) / (heads C x i + tails C x i + w)

def penalty (x y : P → ℝ) (w : ℝ) (i : P) :=
  w*(y i - x i)^2/(y i * (1-y i))

end
end WholeGeneML
