import Mathlib

/-!
Definitions for the exact GeoPIP segmentation marginal.

A block weight `b i l` is the probability of the fixed observed block of
length `l` starting after column `i`. The ordinary PIP pruning formula is an
external source of these weights. Zero-length blocks have the separate,
position-independent probability `e`.
-/

namespace GeoPIPMarginal

open scoped BigOperators

abbrev Code := ℕ × List (ℕ × ℕ)

/-- A positive length is stored one less than its actual value. -/
def decodeTail : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (a, r) :: xs => (a + 1) :: (List.replicate r 0 ++ decodeTail xs)

/-- The initial zero run, then positive blocks and their following zero runs. -/
def decode (c : Code) : List ℕ := List.replicate c.1 0 ++ decodeTail c.2

def encode : List ℕ → Code
  | [] => (0, [])
  | 0 :: xs => ((encode xs).1 + 1, (encode xs).2)
  | (a + 1) :: xs => (0, (a, (encode xs).1) :: (encode xs).2)

def emptyCount (c : Code) : ℕ := c.1 + (c.2.map Prod.snd).sum

def visibleProduct (b : ℕ → ℕ → ℝ) : ℕ → List (ℕ × ℕ) → ℝ
  | _, [] => 1
  | i, (a, _) :: xs => b i (a + 1) * visibleProduct b (i + (a + 1)) xs

def rawProduct (e : ℝ) (b : ℕ → ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | i, 0 :: xs => e * rawProduct e b i xs
  | i, (a + 1) :: xs => b i (a + 1) * rawProduct e b (i + (a + 1)) xs

/-- The original geometric prior on a nonempty list of latent blocks. -/
def rawWeight (rho e : ℝ) (b : ℕ → ℕ → ℝ) (i : ℕ) (xs : List ℕ) : ℝ :=
  if xs = [] then 0 else
    rho * (1 - rho) ^ (xs.length - 1) * rawProduct e b i xs

/-- `Runs k` records k+1 zero-run lengths around k positive blocks. -/
def Runs : ℕ → Type
  | 0 => ℕ
  | k + 1 => ℕ × Runs k

def runCount : (k : ℕ) → Runs k → ℕ
  | 0, r => r
  | k + 1, r => r.1 + runCount k r.2

def runWeight (s : ℝ) : (k : ℕ) → Runs k → ℝ
  | 0, r => s ^ (show ℕ from r)
  | k + 1, r => s ^ r.1 * runWeight s k r.2

/-- Construct a concrete code from positive lengths-minus-one and zero runs. -/
def codeOf : (xs : List ℕ) → Runs xs.length → Code
  | [], r => (r, [])
  | a :: xs, r => (r.1, (a, (codeOf xs r.2).1) :: (codeOf xs r.2).2)

def blockProduct (b : ℕ → ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | i, a :: xs => b i a * blockProduct b (i + a) xs

/-- The finite nonempty segmentation sum; each composition has positive blocks. -/
noncomputable def visibleSum (b : ℕ → ℕ → ℝ) (t : ℝ) (i n : ℕ) : ℝ :=
  ∑ c : Composition n, t ^ c.length * blockProduct b i c.blocks

/-- First visible-block-count moment of the finite positive segmentation sum. -/
noncomputable def visibleMoment (b : ℕ → ℕ → ℝ) (t : ℝ) (i n : ℕ) : ℝ :=
  ∑ c : Composition n, (c.length : ℝ) * t ^ c.length * blockProduct b i c.blocks

/-- Exact likelihood in the canonical latent-state coordinates. -/
noncomputable def marginal (rho e : ℝ) (b : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then ∑' z : ℕ, rho * (1 - rho) ^ z * e ^ (z + 1)
  else ∑ c : Composition n,
    ∑' r : Runs (c.blocks.map (· - 1)).length,
      rawWeight rho e b 0 (decode (codeOf (c.blocks.map (· - 1)) r))

noncomputable def closure (rho e : ℝ) : ℝ := (1 - (1 - rho) * e)⁻¹

/-- Posterior mass of the empty runs, conditional on k visible blocks. -/
def gapPosterior (s : ℝ) (k : ℕ) (r : Runs k) : ℝ :=
  (1 - s) ^ (k + 1) * runWeight s k r

/-- A general finite weighted posterior expectation. -/
noncomputable def average {α : Type*} [Fintype α] (p f : α → ℝ) : ℝ :=
  ∑ x, p x * f x

end GeoPIPMarginal
