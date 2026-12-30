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

def forward (q : ℝ) (k : WordPair σ → ℝ) (p : WordPair σ) : ℝ :=
  ∑' n, q^n*repeatedCycles k n p

def markedCycles (k r : WordPair σ → ℝ) : ℕ → WordPair σ → ℝ
  | 0 => fun _ => 0
  | n+1 => convolve (markedCycles k r n) k + convolve (repeatedCycles k n) r

def forwardMarks (q : ℝ) (k r : WordPair σ → ℝ) (p : WordPair σ) : ℝ :=
  ∑' n, q^n*markedCycles k r n p

def directed (b : Parameters) (em : Emissions σ) (branch : Fin 2) (insertion : Bool) :
    WordPair σ → ℝ :=
  let anc := ancestorWeight b em
  let fst := firstInsertWeight b em
  let snd := secondInsertWeight b em
  if insertion then
    if branch = 0 then convolve (convolvePositive anc fst) snd
    else convolvePositive (convolve anc fst) snd
  else
    convolve (convolve (fun p =>
      if (if branch = 0 then p.1.length else p.2.length) = 0 then anc p else 0) fst) snd

def solves (q : ℝ) (k seed A : WordPair σ → ℝ) : Prop :=
  ∀ p, A p = seed p + q*convolve A k p

def phasedWith (q : ℝ) (b : Parameters) (em : Emissions σ)
    (seed A B C : WordPair σ → ℝ) : Prop :=
  ∀ w,
    let Bpos := q * convolvePositive A (ancestorWeight b em) w
    let Cpos := convolvePositive B (firstInsertWeight b em) w
    let Epos := convolvePositive C (secondInsertWeight b em) w
    A w = (seed w + (1 - b.u 1) * ((1 - b.u 0) * Bpos + Cpos) + Epos) /
      (1 - q * bothSilent b) ∧
    B w = q * (1 - b.p 0) * (1 - b.p 1) * A w + Bpos ∧
    C w = (1 - b.u 0) * B w + Cpos

end OrientedBlocks
