module

public import Mathlib

@[expose] public section

namespace HomoplasyCompletion

open Finset
open scoped BigOperators

abbrev Word (m : ℕ) := Fin m → Bool
abbrev Phase (n m copies : ℕ) := Fin n → Fin copies → Word m
abbrev Data (n m : ℕ) := Fin n → Fin m → Option ℕ
abbrev Sites (m : ℕ) := Finset (Fin m)
abbrev Gamete := Bool × Bool
abbrev Mask := Finset Gamete

def Dose {n m copies : ℕ} (h : Phase n m copies) (r : Fin n) (i : Fin m) : ℕ :=
  ∑ c : Fin copies, if h r c i then 1 else 0

def FitsOn {n m copies : ℕ} (data : Data n m) (h : Phase n m copies)
    (cols : Sites m) : Prop :=
  ∀ r i d, i ∈ cols → data r i = some d → Dose h r i = d

def EqualOn {n m copies : ℕ} (cols : Sites m) (a b : Phase n m copies) : Prop :=
  ∀ r c i, i ∈ cols → a r c i = b r c i

def GametesInRow {n m copies : ℕ} (h : Phase n m copies)
    (r : Fin n) (i j : Fin m) : Mask :=
  univ.image fun c : Fin copies => (h r c i, h r c j)

def PairConflict {n m copies : ℕ} (h : Phase n m copies) (i j : Fin m) : Prop :=
  (univ : Finset (Fin n)).biUnion (fun r => GametesInRow h r i j) = univ

def Potential {n m copies : ℕ} (data : Data n m) (i j : Fin m) : Prop :=
  ∃ h : Phase n m copies, FitsOn data h univ ∧ PairConflict h i j

def reachable : List (Finset Mask) → Finset Mask
  | [] => {∅}
  | options :: tail => (options.product (reachable tail)).image fun ab => ab.1 ∪ ab.2

def HammingOn {m : ℕ} (cols : Sites m) (a b : Word m) : ℕ :=
  (cols.filter fun i => a i ≠ b i).card

def IsPartition {m : ℕ} (groups : Finset (Sites m)) : Prop :=
  groups.biUnion id = univ ∧
    ∀ a ∈ groups, ∀ b ∈ groups, a ≠ b → Disjoint a b

def CubeConnected {m : ℕ} (vertices : Finset (Word m)) : Prop :=
  vertices.Nonempty ∧ ∀ a ∈ vertices, ∀ b ∈ vertices,
    Relation.ReflTransGen
      (fun x y => x ∈ vertices ∧ y ∈ vertices ∧ HammingOn univ x y = 1) a b

def Explains {n m copies : ℕ} (data : Data n m)
    (vertices : Finset (Word m)) : Prop :=
  ∃ h : Phase n m copies, FitsOn data h univ ∧ ∀ r c, h r c ∈ vertices

def VariesAtEverySite {m : ℕ} (vertices : Finset (Word m)) : Prop :=
  ∀ i, (∃ a ∈ vertices, a i = false) ∧ ∃ b ∈ vertices, b i = true

noncomputable def ConstantSites {n m copies : ℕ} (h : Phase n m copies) : Finset (Fin m) := by
  classical
  exact univ.filter fun i => ∀ r c s d, h r c i = h s d i

end HomoplasyCompletion
