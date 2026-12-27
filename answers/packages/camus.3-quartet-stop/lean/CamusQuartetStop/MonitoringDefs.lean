module
public import CamusQuartetStop.Inference

@[expose] public noncomputable section
namespace CamusQuartetStop
open Finset
open scoped Classical

def crosses {Ω : Type*} {n : ℕ} (w : Ω → ℝ) (b : ℝ) (x : Fin n → Ω) : Prop :=
  ∃ k ≤ n, b ≤ ∏ i : Fin n, if i.val < k then w (x i) else 1

def factor {A : Type*} (a : A) (q r : Resolution) (x : A → Resolution) : ℝ :=
  1 + ((if x a = q then (1 : ℝ) else 0) - (if x a = r then (1 : ℝ) else 0)) / 2

def sequential {A : Type*} {n : ℕ} (outside : Finset (A × Resolution))
    (x : Fin n → A → Resolution) (b : ℝ) : Finset (A × Resolution) :=
  outside.filter fun z => ∃ r, r ≠ z.2 ∧ crosses (factor z.1 z.2 r) b x

end CamusQuartetStop
