module

public import OrientedBlocks.PgfDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type}

def joinPair (p : WordPair σ × WordPair σ) : WordPair σ :=
  (p.1.1 ++ p.2.1, p.1.2 ++ p.2.2)

abbrev Cuts (w : WordPair σ) := {p : WordPair σ × WordPair σ // joinPair p = w}

def weighted (f : WordPair σ → ℝ) (z w : ℝ) (p : WordPair σ) : ℝ :=
  f p * z ^ p.1.length * w ^ p.2.length

def HasWeight (f : WordPair σ → ℝ) (z w a : ℝ) : Prop :=
  (∀ p, 0 ≤ f p) ∧ HasSum (weighted f z w) a

def ancestralPgf (b : Parameters) (z w : ℝ) : ℝ :=
  (1-b.p 0)*(1-b.p 1) + b.p 0*(1-b.p 1)*pgf b.deletion z +
  (1-b.p 0)*b.p 1*pgf b.deletion w + b.p 0*b.p 1*pgf b.deletion (z*w)

def independentWord (em : Emissions σ) (p : WordPair σ) : ℝ :=
  wordWeight em p.1 * wordWeight em p.2

def sharedWord (em : Emissions σ) (p : WordPair σ) : ℝ :=
  (List.zipWith em.shared p.1 p.2).prod

def sharedCycle (b : Parameters) (m : ℕ) : ℝ :=
  b.p 0*b.p 1*b.deletion m*(1-b.u 0)*(1-b.u 1)

def sharedCoeff (b : Parameters) (m : ℕ) (n : ℕ) : ℝ :=
  (n : ℝ)*sharedCycle b m*bothSilent b ^ (n-1)
end OrientedBlocks
