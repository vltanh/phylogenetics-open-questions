import Mathlib

/-!
The exact Boolean tests in Gotoh (1993), equations (8)--(11).
`lo` records Q <= R and `hi` records Q >= R.  The score model is
proved for literal one-marker rows in `OneHot.lean`, not assumed as
an unproved property of the source algorithm.
-/
namespace OneHotPruning

@[ext] structure Signature (α : Type*) where
  lo : Finset α
  hi : Finset α
  deriving DecidableEq

variable {α : Type*} [DecidableEq α]

def loCount (s : Signature α) : ℚ := s.lo.card

def hiCount (s : Signature α) : ℚ := s.hi.card

def dScore (K δ : ℚ) (s : Signature α) : ℚ :=
  K - δ * (loCount s + hiCount s)

def eScore (K δ v : ℚ) (s : Signature α) : ℚ :=
  dScore K δ s + v * loCount s

def fScore (K δ v : ℚ) (s : Signature α) : ℚ :=
  dScore K δ s + v * hiCount s

def gScore (K δ v : ℚ) (s : Signature α) : ℚ :=
  dScore K δ s + v * (loCount s + hiCount s)

/-- Equivalent to the disjunction of strict Boolean inequalities (8A),(8B). -/
def passD (s r : Signature α) : Prop :=
  s = r ∨ ¬ (r.lo ⊆ s.lo ∧ r.hi ⊆ s.hi)

/-- Equivalent to (9B),(9C), with the chosen reference retained. -/
def passE (s r : Signature α) : Prop :=
  s = r ∨ ¬ (s.lo ⊆ r.lo ∧ r.hi ⊆ s.hi)

/-- Equivalent to (10A),(10B), with the chosen reference retained. -/
def passF (s r : Signature α) : Prop :=
  s = r ∨ ¬ (r.lo ⊆ s.lo ∧ s.hi ⊆ r.hi)

def passG (K δ v : ℚ) (s r : Signature α) : Prop :=
  s = r ∨ dScore K δ s < gScore K δ v r

def covers (s : Signature α) : Prop :=
  ∀ x : α, x ∈ s.lo ∨ x ∈ s.hi

/-- The two losses are disjoint for a covered target signature, so this is
exactly the Boolean-union penalty of Kececioglu--Starrett dominance pruning. -/
def losses (r s : Signature α) : ℚ :=
  (r.lo \ s.lo).card + (r.hi \ s.hi).card

def dominates (K δ v : ℚ) (r s : Signature α) : Prop :=
  dScore K δ s ≥ dScore K δ r + v * losses r s

/-- One arbitrary pass of all four source tests, on distinct signatures. -/
noncomputable def suite (S : Finset (Signature α)) (K δ v : ℚ)
    (rd re rf rg : Signature α) : Finset (Signature α) := by
  classical
  exact S.filter (fun s => passD s rd ∧ passE s re ∧ passF s rf ∧ passG K δ v s rg)

/-- Zero is the timestamp of a row whose single letter has not been consumed. -/
def active (t : ℕ) : ℚ := if t = 0 then 0 else 1

def dormant (a b : ℕ) : ℚ := if a = 0 ∧ b = 0 then 1 else 0

/-- Ordinary affine sum-of-pairs cost after removing gap-gap columns.
Each row contains at most one letter.  Unlike an abstract score oracle,
this definition lists all possible pairwise alignments explicitly. -/
def pairCost (u v δ : ℚ) (a b : ℕ) : ℚ :=
  if a = 0 then (if b = 0 then 0 else u + v)
  else if b = 0 then u + v
  else if a = b then 2 * (u + v) - δ
  else 2 * (u + v)

def pairBase (u v δ : ℚ) (a b : ℕ) : ℚ :=
  (u + v) * (active a + active b) + δ * (1 + dormant a b)

noncomputable def timeSignature {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (a : M → ℕ) (b : N → ℕ) : Signature (M × N) := by
  classical
  exact ⟨Finset.univ.filter (fun p => b p.2 ≤ a p.1),
    Finset.univ.filter (fun p => a p.1 ≤ b p.2)⟩

def crossCost {M N : Type*} [Fintype M] [Fintype N]
    (u v δ : ℚ) (a : M → ℕ) (b : N → ℕ) : ℚ :=
  ∑ p : M × N, pairCost u v δ (a p.1) (b p.2)

def nodeBase {M N : Type*} [Fintype M] [Fintype N]
    (u v δ : ℚ) (a : M → ℕ) (b : N → ℕ) : ℚ :=
  ∑ p : M × N, pairBase u v δ (a p.1) (b p.2)

/-- Three actual allowed alignment blocks, all ending with a diagonal.
0: DDD; 1: HDVD; 2: VDHD.  H consumes a column from A. -/
inductive Move where
  | H | V | D
  deriving DecidableEq, Fintype, Repr

def block (c : Fin 3) : List Move :=
  if c = 0 then [.D, .D, .D]
  else if c = 1 then [.H, .D, .V, .D]
  else [.V, .D, .H, .D]

def localA (c j : Fin 3) : ℕ :=
  if c = 0 then j.val + 1
  else if c = 1 then ![1, 2, 4] j
  else ![2, 3, 4] j

def localB (c j : Fin 3) : ℕ :=
  if c = 0 then j.val + 1
  else if c = 1 then ![2, 3, 4] j
  else ![1, 2, 4] j

def width (c : Fin 3) : ℕ := (block c).length

def offset {k : ℕ} (x : Fin k → Fin 3) (b : Fin k) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k => i < b), width (x i)

def stampA {k : ℕ} (x : Fin k → Fin 3) (p : Fin k × Fin 3) : ℕ :=
  offset x p.1 + localA (x p.1) p.2

def stampB {k : ℕ} (x : Fin k → Fin 3) (p : Fin k × Fin 3) : ℕ :=
  offset x p.1 + localB (x p.1) p.2

noncomputable def blockSignature {k : ℕ} (x : Fin k → Fin 3) :
    Signature ((Fin k × Fin 3) × (Fin k × Fin 3)) :=
  timeSignature (stampA x) (stampB x)

noncomputable def blockFamily (k : ℕ) :
    Finset (Signature ((Fin k × Fin 3) × (Fin k × Fin 3))) := by
  classical
  exact Finset.univ.image (fun x : Fin k → Fin 3 => blockSignature x)

/-- The allowed-path condition is local: adjacent H,V and V,H are forbidden. -/
def allowed (p : List Move) : Prop :=
  p.IsChain (fun a b => ¬ (a = .H ∧ b = .V) ∧ ¬ (a = .V ∧ b = .H))

def trace {k : ℕ} (x : Fin k → Fin 3) : List Move :=
  (List.ofFn x).flatMap block

/-- Literal time parser: every move advances the clock; `skip` consumes no row. -/
def timesFrom (skip : Move) (t : ℕ) : List Move → List ℕ
  | [] => []
  | m :: p => if m = skip then timesFrom skip (t + 1) p
      else (t + 1) :: timesFrom skip (t + 1) p

def timesA (p : List Move) : List ℕ := timesFrom .V 0 p

def timesB (p : List Move) : List ℕ := timesFrom .H 0 p

def consumesA (p : List Move) : ℕ := p.count .H + p.count .D

def consumesB (p : List Move) : ℕ := p.count .V + p.count .D

/-- Source path semantics for rows ordered first by block, then by local index.
The timestamps are read from actual moves, and both profiles' orders are fixed. -/
def Realizes {k : ℕ}
    (s : Signature ((Fin k × Fin 3) × (Fin k × Fin 3))) (p : List Move) : Prop :=
  allowed p ∧ consumesA p = 3 * k ∧ consumesB p = 3 * k ∧
  ∃ a b : (Fin k × Fin 3) → ℕ,
    timesA p = (List.ofFn (fun i => List.ofFn (fun j => a (i, j)))).flatten ∧
    timesB p = (List.ofFn (fun i => List.ofFn (fun j => b (i, j)))).flatten ∧
    timeSignature a b = s

end OneHotPruning
