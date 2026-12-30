module

public import RareDiscordance.LawDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


variable {X : Type*} [Fintype X]

def risk (q : X → X → ℕ) (x : X) : ℕ := ∑ z, q x z

def Falling (q : X → X → ℕ) : Prop :=
  ∀ x z, 0 < q x z → risk q z < risk q x

def Within (q : X → X → ℕ) (i : ℕ) (p : X → ℝ) : Prop :=
  ProbabilityVector p ∧ ∀ x, i < risk q x → p x = 0

def incoming (q : X → X → ℕ) (p : X → ℝ) (z : X) : ℝ := ∑ x, p x * q x z

def forward (q : X → X → ℕ) (p : X → ℝ) (z : X) : ℝ :=
  incoming q p z - p z * risk q z

def clockStep (q : X → X → ℕ) (i : ℕ) (p : X → ℝ) (z : X) : ℝ :=
  p z * (1 - risk q z / (i : ℝ)) + incoming q p z / (i : ℝ)

def layers (q : X → X → ℕ) (p : X → ℝ) (L : ℕ) : ℕ → X → ℝ
  | 0 => p
  | k + 1 => clockStep q (L - k) (layers q p L k)

def bernstein (L k : ℕ) (x : ℝ) : ℝ :=
  (1 - x) ^ k * x ^ (L - k) * L.choose k

def flux (L : ℕ) (x : ℝ) (k : ℕ) : ℝ := bernstein L k x * ↑(L - k : ℕ)

def arriving (L : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => flux L x k

def propagateBranch (q : X → X → ℕ) (p : X → ℝ) (L : ℕ) (x : ℝ) (z : X) : ℝ :=
  ∑ k ∈ Finset.range (L + 1), bernstein L k x * layers q p L k z

end RareDiscordance
