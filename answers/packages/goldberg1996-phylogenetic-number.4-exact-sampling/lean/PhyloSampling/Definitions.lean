import Mathlib

open scoped BigOperators

namespace PhyloSampling

abbrev Profile (n k r : ℕ) := Fin n → Fin k → Fin r
abbrev ParentMap (n : ℕ) := Fin n → Fin n
abbrev Admission (n : ℕ) := Fin n → Fin n → Bool

def rootConnected {n : ℕ} (root : Fin n) (parent : ParentMap n) : Prop :=
  parent root = root ∧ ∀ v, ∃ t ≤ n, (Function.iterate parent t) v = root

noncomputable def histories {n : ℕ} (root : Fin n) (allowed : Admission n) :
    Finset (ParentMap n) := by
  classical
  exact Finset.univ.filter fun p => rootConnected root p ∧
    ∀ v, v ≠ root → allowed (p v) v = true

def enters {n k r : ℕ} (profile : Profile n k r) (parent : ParentMap n)
    (j : Fin k) (s : Fin r) (v : Fin n) : Prop :=
  profile (parent v) j ≠ s ∧ profile v j = s

noncomputable def incomingCount {n k r : ℕ} (profile : Profile n k r)
    (parent : ParentMap n) (j : Fin k) (s : Fin r) : ℕ := by
  classical
  exact (Finset.univ.filter (enters profile parent j s)).card

noncomputable def polyArc {n k r : ℕ} (profile : Profile n k r) (allowed : Admission n)
    (parent child : Fin n) : MvPolynomial (Fin k × Fin r) ℤ :=
  if allowed parent child = true ∧ parent ≠ child then
    ∏ j, if profile parent j ≠ profile child j then
      MvPolynomial.X (j, profile child j) else 1
  else 0

noncomputable def reducedLap {n k r : ℕ} (profile : Profile n k r) (allowed : Admission n)
    (root : Fin n) :
    Matrix {i : Fin n // i ≠ root} {i : Fin n // i ≠ root} (MvPolynomial (Fin k × Fin r) ℤ) :=
  fun u v => if u = v then ∑ a, polyArc profile allowed a v.val
    else -polyArc profile allowed u.val v.val

def fixParent {n : ℕ} (allowed : Admission n) (child p : Fin n) : Admission n :=
  fun u v => if v = child ∧ u ≠ p then false else allowed u v

noncomputable def sameColorWeight {n r : ℕ} (color : Fin n → Fin r)
    (u v : Fin n) : MvPolynomial (Fin r) ℤ :=
  if color u = color v then MvPolynomial.X (color u) else 1

def colorSize {n r : ℕ} (color : Fin n → Fin r) (s : Fin r) : ℕ :=
  (Finset.univ.filter fun x => color x = s).card

def undirectedSameState {n k r : ℕ} (profile : Profile n k r) (parent : ParentMap n)
    (j : Fin k) (s : Fin r) (u v : Fin n) : Prop :=
  (parent v = u ∨ parent u = v) ∧ profile u j = s ∧ profile v j = s

def componentRepresentatives {n k r : ℕ} (profile : Profile n k r) (parent : ParentMap n)
    (j : Fin k) (s : Fin r) (chosen : Finset (Fin n)) : Prop :=
  (∀ v ∈ chosen, profile v j = s) ∧
  (∀ v, profile v j = s →
    ∃! x, x ∈ chosen ∧ Relation.ReflTransGen (undirectedSameState profile parent j s) v x)

end PhyloSampling
