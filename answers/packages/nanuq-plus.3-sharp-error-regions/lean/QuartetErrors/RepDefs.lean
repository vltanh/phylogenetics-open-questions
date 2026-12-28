module

public import QuartetErrors.Defs

@[expose] public section

noncomputable section
namespace QuartetErrors

/-- The hidden state determines a true topology and the common reporting law
of two conditionally independent estimates. -/
structure Panels (n : ℕ) where
  w : Fin n → ℝ
  t : Fin n → Fin 3
  x : Fin n → Vec

namespace Panels
variable {n : ℕ} (v : Panels n)

def Valid : Prop :=
  (∀ k, 0 ≤ v.w k) ∧ (∑ k, v.w k) = 1 ∧
  ∀ k, Prob (v.x k) ∧ ∀ i, v.x k i ≤ v.x k (v.t k)

def Strict : Prop := ∀ k i, i ≠ v.t k → v.x k i < v.x k (v.t k)

def mix (f : Fin n → ℝ) : ℝ := ∑ k, v.w k * f k

def p : Vec := fun i => v.mix (fun k => if v.t k = i then 1 else 0)

def q : Vec := fun i => v.mix (fun k => v.x k i)

def d : Vec := fun i => v.mix (fun k => v.x k i * (1 - v.x k i))

def misses : Vec := fun i => v.mix (fun k => if v.t k = i then 1 - v.x k i else 0)

def spurious : Vec := fun i => v.mix (fun k => if v.t k = i then 0 else v.x k i)

def err : ℝ := v.mix (fun k => 1 - v.x k (v.t k))

def joint : Channel := fun i j => v.mix (fun k => v.x k i * v.x k j)

end Panels

def panelA : Panels 3 where
  w := ![1 / 4, 1 / 4, 1 / 2]
  t := ![1, 0, 2]
  x := ![![1 / 4, 3 / 4, 0], ![3 / 4, 1 / 4, 0], ![0, 0, 1]]

def panelB : Panels 3 where
  w := ![25 / 82, 8 / 41, 1 / 2]
  t := ![1, 0, 2]
  x := ![![3 / 10, 7 / 10, 0], ![13 / 16, 3 / 16, 0], ![0, 0, 1]]

def boxFits (l u : Vec) (b : ℝ) : Prop :=
  max 0 (max ((1 - u 0) / 2) (max (l 1) (l 2))) ≤
  min b (min ((1 - l 0) / 2) (min (u 1) (u 2)))

end QuartetErrors
