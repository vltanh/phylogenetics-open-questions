module

public import MixedTopology.Defs

@[expose] public noncomputable section

namespace MixedTopology
open Finset

def crossed (d q : ℝ) := (1-7*d/8)*q^2/9+d/8

def forward (h : ℝ) (z : ℕ → ℝ) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | t+1 => (1-h)*forward h z p t+h*z t

end MixedTopology
