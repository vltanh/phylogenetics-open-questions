import Mathlib

noncomputable section
open scoped BigOperators

namespace HyperplaneHardness

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- A coordinate always has a distinct competitor. -/
def othersNonempty (i : ι) : (Finset.univ.erase i).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨j, by simp [hj]⟩

/-- Second-smallest score minus smallest score, written without sorting. -/
def gap (z : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i => (Finset.univ.erase i).inf' (othersNonempty i) (fun j => z j - z i))

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Finite suppression. No extended-real entries occur. -/
def suppression : ℝ := (Fintype.card V : ℝ) + 1

def apex (x : V → ℝ) : Option V → ℝ
  | none => 0
  | some i => x i

def unaryData (i : V) : Option V → ℝ
  | none => -1
  | some j => if j = i then 0 else -suppression (V := V)

def setData (S : Finset V) : Option V → ℝ
  | none => 0
  | some j => if j ∈ S then 0 else -suppression (V := V)

def unaryScore (x : V → ℝ) (i : V) : Option V → ℝ :=
  fun j => apex x j - unaryData i j

def setScore (x : V → ℝ) (S : Finset V) : Option V → ℝ :=
  fun j => apex x j - setData S j

def loss (H : Finset (Finset V)) (x : V → ℝ) : ℝ :=
  (∑ i : V, gap (unaryScore x i)) + ∑ S ∈ H, gap (setScore x S)

def Hits (H : Finset (Finset V)) (C : Finset V) : Prop :=
  ∀ S ∈ H, ∃ i ∈ S, i ∈ C

def WellFormed (H : Finset (Finset V)) : Prop := ∀ S ∈ H, S.Nonempty

def binaryPoint (C : Finset V) (i : V) : ℝ := if i ∈ C then 0 else 1

def clip (a : ℝ) : ℝ := min 1 (max 0 a)

def InCube (x : V → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def IsBinary (x : V → ℝ) : Prop := ∀ i, x i = 0 ∨ x i = 1

/-- Empty sets are assigned zero only to make this total; the reduction requires WellFormed. -/
def setMin (S : Finset V) (x : V → ℝ) : ℝ :=
  if h : S.Nonempty then S.inf' h x else 0

def reduced (H : Finset (Finset V)) (x : V → ℝ) : ℝ :=
  (∑ i : V, (1 - x i)) + ∑ S ∈ H, setMin S x

end HyperplaneHardness
