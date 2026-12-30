module

public import OrientedBlocks.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type}

def independent (e : Emissions σ) : Emissions σ :=
  ⟨e.letter,fun x y => e.letter x * e.letter y⟩

def calibrated (e : Emissions σ) (F : Emissions σ → ℝ) (γ T : ℝ) : Prop :=
  F (independent e) = 0 ∧ F e = Real.exp (-γ*T)

def totalTime (t : Fin 2 → ℝ) := t 0 + t 1

def resetChannel (π : σ → ℝ) (r : ℝ) : Emissions σ :=
  ⟨π,fun x y => (1-r)*π x*π y + if x = y then r*π x else 0⟩

def offDiagonal (x y : σ) (e : Emissions σ) : ℝ :=
  1 - e.shared x y / (e.letter x * e.letter y)

def branchClocks (b : Parameters) (t δ η : Fin 2 → ℝ) : Prop :=
  ∀ i, b.p i = Real.exp (-δ i * t i) ∧ b.u i = 1 - Real.exp (-η i * t i)

def covarianceTest [Fintype σ] (v : σ → ℝ) (e : Emissions σ) : ℝ :=
  ∑ x, v x * ∑ y, e.shared x y * v y
end OrientedBlocks
