module

public import OrientedBlocks.WordDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type}

def residual (em : Emissions σ) (a : ℕ → ℕ → ℝ) (p : WordPair σ) : ℝ :=
  a p.1.length p.2.length * independentWord em p

def diagonal (em : Emissions σ) (m : ℕ) (s : ℝ) (p : WordPair σ) : ℝ :=
  if p.1.length = m ∧ p.2.length = m then s * sharedWord em p else 0

def onSquare (m : ℕ) (f g : WordPair σ → ℝ) : Prop :=
  ∀ p, p.1.length ≤ m → p.2.length ≤ m → f p = g p

def decomposes (em : Emissions σ) (m : ℕ) (s : ℝ) (f : WordPair σ → ℝ) : Prop :=
  ∃ a : ℕ → ℕ → ℝ, onSquare m f (residual em a + diagonal em m s)

def lengthProduct (a b : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (k+1), a i j * b (n-i) (k-j)
end OrientedBlocks
