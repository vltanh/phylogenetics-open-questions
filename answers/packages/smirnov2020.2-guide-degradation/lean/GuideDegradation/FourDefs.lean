module
public import GuideDegradation.Defs

@[expose] public section
namespace GuideDegradation
open Finset

abbrev BlockOrder := Equiv.Perm (Fin 4)
abbrev BlockLeaf (k : ℕ) := Fin 4 × Fin k
abbrev BlockTree (k : ℕ) := Finset (Finset (BlockLeaf k))

/-- Positions of A, B, C, D in the order B, D, A, C. -/
def crossed : BlockOrder where
  toFun := ![2,0,3,1]
  invFun := ![1,3,0,2]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

def slot (k : ℕ) (p : BlockOrder) (x : BlockLeaf k) : ℕ :=
  x.2.val + k * (p x.1).val

def segment (k : ℕ) (p : BlockOrder) (a b : ℕ) : Finset (BlockLeaf k) :=
  univ.filter fun x => a ≤ slot k p x ∧ slot k p x < b

/-- Side of the cut at position t omitting the first leaf of block A. -/
def spineCut (k : ℕ) (p : BlockOrder) (t : ℕ) : Finset (BlockLeaf k) :=
  if k * (p 0).val < t then (segment k p 0 t)ᶜ else segment k p 0 t

def spine (k : ℕ) (p : BlockOrder) : BlockTree k :=
  (Icc 2 (4*k-2)).image (spineCut k p)

/-- Prefix traces, including the empty and full traces, on one block. -/
def traces (k : ℕ) (p : BlockOrder) (b : Fin 4) : Finset (Finset (Fin k)) :=
  (Icc 0 (4*k)).image fun t => univ.filter fun i => slot k p (b,i) < t

def splitsBlock (k : ℕ) (s : Finset (BlockLeaf k)) (b : Fin 4) : Prop :=
  ∃ i j, (b,i) ∈ s ∧ (b,j) ∉ s

/-- An index cut maximizes the smaller side in the interval [a,b). -/
def bestCut (a b t : ℕ) : Prop :=
  a < t ∧ t < b ∧ ∀ u, a < u → u < b → min (u-a) (b-u) ≤ min (t-a) (b-t)

def fourDecomposition (k : ℕ) (T : BlockTree k) : Prop :=
  ∃ p : BlockOrder, T = spine k p ∧
    (∀ t, bestCut 0 (4*k) t ↔ t = 2*k) ∧
    (∀ t, bestCut 0 (2*k) t ↔ t = k) ∧
    (∀ t, bestCut (2*k) (4*k) t ↔ t = 3*k) ∧
    (∀ b : Fin 4, segment k p (k*(p b).val) (k*((p b).val+1)) =
      univ.filter fun x => x.1 = b)

/-- The candidate family may contain arbitrary other binary mergers.
It includes the concatenations with the prescribed within-block orders. -/
def mergerFamily (k : ℕ) (C : Finset (BlockTree k)) : Prop :=
  (∀ R ∈ C, R.card ≤ 4*k-3) ∧ ∀ p : BlockOrder,
    (∀ b, traces k p b = traces k 1 b) →
    (∀ s ∈ spine k p, ∀ b c, splitsBlock k s b → splitsBlock k s c → b = c) →
    spine k p ∈ C

def blockStep (k : ℕ) (T R : BlockTree k) : Prop :=
  fourDecomposition k T ∧
  ∃ C, mergerFamily k C ∧ Optimal C (spine k crossed) R

def blockRun (k : ℕ) : ℕ → BlockTree k
  | 0 => spine k 1
  | _ + 1 => spine k crossed

end GuideDegradation
