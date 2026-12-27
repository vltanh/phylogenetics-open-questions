import Mathlib

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace Smuve

noncomputable def zetaNormalizer (s : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s)

noncomputable def gapKernel (s : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ (-s) / zetaNormalizer s

def geometricSum {r : ℕ} (d q : Fin r → ℝ) (k : ℕ) : ℝ :=
  ∑ l, d l * (q l) ^ (k - 1)

def lookback (z : ℕ → ℝ) (d q : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, d * q ^ (j - 1 - k) * z k

def eventPathWeight (w : ℕ → ℝ) (edges : List ℕ) : ℝ :=
  (edges.map w).prod

def totalWeight {F : Type} [Fintype F] (w : F → ℝ) : ℝ := ∑ f, w f

def posteriorTV {F : Type} [Fintype F] (p q : F → ℝ) : ℝ :=
  (∑ f, |p f / totalWeight p - q f / totalWeight q|) / 2

def markedGapReward (g h : ℕ → ℝ) (k : ℕ) : ℝ := h k / g k

end Smuve
