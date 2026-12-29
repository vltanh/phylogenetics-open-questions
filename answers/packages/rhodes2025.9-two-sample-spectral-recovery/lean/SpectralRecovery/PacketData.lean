module

public import SpectralRecovery.TensorData

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Packets
noncomputable section
open scoped Classical

open Finset

variable {ι R : Type*} [Fintype ι] [Fintype R]

/-- Conditional on a common route, a specified pair merges once per epoch.
The entry count includes any exterior lineage tested in that epoch. -/
def drops (n : ι → ℕ) (r : ι → ℝ) := fun i => ((n i : ℝ) - 1) * r i

def pathFactor (n : ι → ℕ) (a b r : ι → ℝ) :=
  ∏ i, r i * Real.exp (r i * ((n i:ℝ)-1) * (a i * (n i:ℝ) - b i*((n i:ℝ)-2)) / 2)

def pathLaw (n : ι → ℕ) (a b : ι → ℝ) (rate : R → ι → ℝ) (weight : R → ℝ) :=
  density (fun j => drops n (rate j)) (fun j => weight j * pathFactor n a b (rate j))

/-- A packet is a group of labelled lineages required to coalesce to one survivor in a specified order. -/
structure Batch (P : Type) [Fintype P] where
  size : P → ℕ
  room : ∀ i, 3 ≤ size i

namespace Batch
variable {P : Type} [Fintype P] [LinearOrder P] (B : Batch P) {E : Type}

abbrev Steps := Σ p, Fin (B.size p - 1)

def left (p q : P) := if q < p then 1 else B.size q

def load (x : P → E) (i : P) :=
  ∑ j, if x j = x i then B.left i j else 0

def slope (x : P → E) (rate : P → ℝ) (e : B.Steps) :=
  rate e.1 * ((B.load x e.1:ℝ) - e.2.val - 1)

def Ordered {n : ℕ} (x : P → Fin n) (a : Fin n → P) :=
  (∀ b, x (a b) = b) ∧ Monotone x ∧ (∀ i, a (x i) ≤ i) ∧
    Monotone (fun b => B.load x (a b))

end Batch

end
end SpectralRecovery.Packets
