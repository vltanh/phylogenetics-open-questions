module

public import BlobLevels.Defs

@[expose] public noncomputable section

open Finset

namespace BlobLevels

abbrev Sample (n : ℕ) := Fin n → Fin 3

def mass {n : ℕ} (δ : ℝ) (x : Sample n) : ℝ :=
  ∏ i, (if x i = 0 then 1/3+δ else 1/3-δ/2)

def power {n : ℕ} (keep : Sample n → ℝ) (δ : ℝ) : ℝ :=
  ∑ x, mass δ x * keep x

def worst {n : ℕ} (f m : ℝ) (keep : Sample n → ℝ) (δ : ℝ) : ℝ :=
  max (f * power keep 0) (m * (1-power keep δ))

def tv (n : ℕ) (δ : ℝ) : ℝ :=
  (∑ x : Sample n, |mass 0 x - mass δ x|) / 2

end BlobLevels
