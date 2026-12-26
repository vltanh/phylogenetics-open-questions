import Mathlib

namespace YuleRecovery

noncomputable section

def Odds := {x : ℝ // 0 ≤ x}

def geom (x z : ℝ) : ℝ := z / (1 + x * (1 - z))

def weight (p x : ℝ) : ℝ := p * (1 + x) / (1 + p * x)

def advance (p x y : ℝ) : ℝ := p * x + y + p * x * y

def pushed (p y : ℝ) (hp : 0 ≤ p) (hy : 0 ≤ y) (x : Odds) : Odds :=
  ⟨advance p x.val y, by
    unfold advance
    exact add_nonneg (add_nonneg (mul_nonneg hp x.property) hy)
      (mul_nonneg (mul_nonneg hp x.property) hy)⟩

def recover (L B : (Odds → ℝ) → ℝ) (p y : ℝ)
    (hp : 0 ≤ p) (hy : 0 ≤ y) (f : Odds → ℝ) : ℝ :=
  L (fun x => weight p x.val * f (pushed p y hp hy x)) +
    L (fun x => weight p x.val) * B f

end

end YuleRecovery
