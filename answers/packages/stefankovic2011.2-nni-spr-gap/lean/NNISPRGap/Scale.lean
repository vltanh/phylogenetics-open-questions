module

public import NNISPRGap.Sampling

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

structure Scale (n : ℕ) where
  s : ℝ
  L : ℝ
  δ : ℝ
  T : ℝ
  H : ℝ
  nodes : 5 ≤ n
  large : 2000 ≤ L
  spos : 0 < s
  dpos : 0 < δ
  ds : δ ≤ s
  st : s ≤ T
  th : 4 * (n:ℝ) * T ≤ H
  small : H ≤ 1/4
  floor : (n:ℝ) * δ ≤ s
  ceiling : 16 * (n:ℝ)^2 * s * L ≤ T
  square : 2 * H^2 ≤ s
  error : 2 * (n:ℝ) * (H + 3 * H^2 / δ) ≤ 1
  low : Real.exp (-2*L) ≤ δ/3
  lower : Real.exp (-L-L/10000) ≤ s/3
  upper : H ≤ Real.exp (-L+L/10000)

def reachable {E X : Type} [Fintype E] (n : ℕ) (f : Report E X) : Prop :=
  ∀ x, ∃ z, f z = x ∧ (flips z).card ≤ n

def isolated {E X : Type} [Fintype E] (f : Report E X) (x : X) (z : E → Letter) : Prop :=
  f z = x ∧ ∀ y, f y = x → (flips y).card < 2 → y = z

def preserved {E X : Type} [Fintype E] (f g : Report E X)
    (a b : E → ℝ) (x : X) : Prop :=
  ∃ i j : E, ∃ z z' : E → Letter, isolated f x z ∧ flips z = {i} ∧
    g z' = x ∧ flips z' = {j} ∧ a i ≤ b j

def cutRealization {E X : Type} [Fintype E] (f g : Report E X)
    (s : ℝ) (b : E → ℝ) (x : X) (k l : ℕ) : Prop :=
  (∀ z, f z = x → k ≤ (flips z).card) ∧
    ∃ z, g z = x ∧ (flips z).card = l ∧ ∀ e ∈ flips z, s ≤ b e


end NNISPRGap
