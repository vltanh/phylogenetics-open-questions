module
public import Mathlib

@[expose] public noncomputable section
namespace PathAdequacy
open Finset Filter Topology
open scoped Classical

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

def NN (P : Mat n) := ∀ i j, 0 ≤ P i j

def TP (P : Mat n) := ∀ i j k l, i < j → k < l →
  P i l * P j k ≤ P i k * P j l

def Band (Q : Mat n) :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧
  (∀ i j, i.val+1 < j.val ∨ j.val+1 < i.val → Q i j = 0)

def euler (Q : Mat n) (m : ℕ) : Mat n := 1 + (m : ℝ)⁻¹ • Q

def PathLimit (P : Mat n) :=
  ∃ Q : Mat n, Band Q ∧ ∀ i j,
    Tendsto (fun m : ℕ => (euler Q m ^ m) i j) atTop (𝓝 (P i j))

def joint (P : Mat n) (v : Fin n → ℝ) : Mat n :=
  fun i j => ∑ k, v k * P k i * P k j

def edge (P : Mat n) (x : Fin n × Fin n) :=
  if x.1 = x.2 then P x.1 x.1 else if x.1 < x.2 then 2*P x.1 x.2 else 0

def LocalBound (w : Fin n × Fin n → ℝ) :=
  ∀ i j l, i < j → j < l → 2*w (i,l)*w (j,j) ≤ w (i,j)*w (j,l)

def sisterDiff (s v : ℝ) := (s-1)/s * (1-v^2)

def outGivenSame (s v w : ℝ) := (s-1)/s * (1 - w*v*(2+(s-2)*v)/(1+(s-1)*v^2))

def outGivenDiff (s v w : ℝ) := (s-2)/s * (1 - 2*w*v/(1+v))

def reset (s v : ℝ) (x y : Fin n) := (1-v)/s + if x = y then v else 0

end PathAdequacy
