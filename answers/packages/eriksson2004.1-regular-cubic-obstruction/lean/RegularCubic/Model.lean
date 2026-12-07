module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators

namespace RegularCubic

abbrev Parents (edges : ℕ) := Fin edges → Fin (edges + 1)
abbrev State (edges : ℕ) := Fin (edges + 1) → Fin 2
abbrev Grade := Fin 4 → ℕ
abbrev FacePair := ℕ × ℕ
abbrev Triple := FacePair × FacePair × FacePair

def binaryParents : Parents 18 :=
  ![0, 0, 2, 2, 3, 3, 4, 4, 1, 1, 5, 5, 6, 6, 7, 7, 8, 8]

def regularParentIndex (d e : ℕ) : ℕ :=
  if e < 3 then 0
  else if e = 3 then 3
  else if e < d + 1 then 0
  else if e < 2 * d + 1 then 1
  else if e < 3 * d + 1 then 2
  else if e < 4 * d then 3 else 4

/-- For arity at least three, indices zero through four are the internal vertices. -/
def regularParents (d : ℕ) : Parents (5 * d) := fun e =>
  ⟨regularParentIndex d e.val % (5 * d + 1), Nat.mod_lt _ (by omega)⟩

def WellFormed {edges : ℕ} (parent : Parents edges) (d : ℕ) : Prop :=
  (∀ e, (parent e).val < e.succ.val) ∧
  (∀ v, let k := (Finset.univ.filter fun e => parent e = v).card
        k = 0 ∨ k = d)

def column {edges : ℕ} (parent : Parents edges) (σ : State edges) : Grade := fun i =>
  (Finset.univ.filter (fun e : Fin edges =>
    2 * (σ (parent e)).val + (σ e.succ).val = i.val)).card

def faceColumn {edges : ℕ} (parent : Parents edges) (d : ℕ) (u : FacePair) : Prop :=
  ∃ σ : State edges, column parent σ 1 = 0 ∧
    column parent σ 2 + column parent σ 3 = d * u.1 ∧ column parent σ 3 = u.2

def lexLE (u v : FacePair) : Prop := u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 ≤ v.2)

def cubicFiber {edges : ℕ} (parent : Parents edges) (d K J : ℕ) : Set Triple :=
  {t | let (u, v, w) := t
       faceColumn parent d u ∧ faceColumn parent d v ∧ faceColumn parent d w ∧
         lexLE u v ∧ lexLE v w ∧ u.1 + v.1 + w.1 = K ∧ u.2 + v.2 + w.2 = J}

abbrev Poly (edges : ℕ) (𝕜 : Type*) [Field 𝕜] := MvPolynomial (State edges) 𝕜

noncomputable def image {edges : ℕ} (parent : Parents edges) (𝕜 : Type*) [Field 𝕜] :
    Poly edges 𝕜 →+* MvPolynomial (Fin 4) 𝕜 :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun σ => ∏ i : Fin 4, (MvPolynomial.X i) ^ column parent σ i)

noncomputable def toricIdeal {edges : ℕ} (parent : Parents edges) (𝕜 : Type*) [Field 𝕜] :
    Ideal (Poly edges 𝕜) :=
  RingHom.ker (image parent 𝕜)

noncomputable def lowDegree {edges : ℕ} (parent : Parents edges) (𝕜 : Type*) [Field 𝕜] :
    Set (Poly edges 𝕜) :=
  {p | p ∈ toricIdeal parent 𝕜 ∧ ∀ m ∈ p.support, m.sum (fun _ exponent => exponent) ≤ 2}

def binaryUpper : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 8
  | 6 => 11
  | 7 => 12
  | 8 => 15
  | _ => 18

def regularUpper (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d - 3
  | 2 => 2 * d - 2
  | 3 => 3 * d - 1
  | 4 => 4 * d - 1
  | _ => 5 * d

def inColumnRange (m : ℕ) (upper : ℕ → ℕ) (u : FacePair) : Prop :=
  u.1 ≤ m ∧ u.1 - 1 ≤ u.2 ∧ u.2 ≤ upper u.1

def binarySkeleton : Parents 8 := ![0, 0, 2, 2, 3, 3, 4, 4]

def regularSkeleton : Parents 4 := ![0, 0, 0, 3]

def skeletonClosed {n : ℕ} (parent : Parents n) (S : Finset (Fin (n + 1))) : Prop :=
  ∀ e, e.succ ∈ S → parent e ∈ S

def skeletonCost {n : ℕ} (parent : Parents n) (S : Finset (Fin (n + 1))) : ℕ :=
  (Finset.univ.filter fun e => parent e ∈ S).card

def binaryMinimum (k : ℕ) : ℕ :=
  ([0, 2, 2, 4, 6, 6, 6, 8, 8, 8] : List ℕ)[k]?.getD 0

def regularMinimum (k : ℕ) : ℕ :=
  ([0, 3, 3, 3, 4, 4] : List ℕ)[k]?.getD 0

def exponentDegree {α : Type*} (m : α →₀ ℕ) : ℕ := m.sum (fun _ n => n)

noncomputable def exponentGrade {α β : Type*} (grade : α → β →₀ ℕ) (m : α →₀ ℕ) : β →₀ ℕ :=
  m.sum (fun a n => n • grade a)

def onlyGrade {α β : Type*} (grade : α → β →₀ ℕ) (target : β →₀ ℕ) (m : α →₀ ℕ) : Prop :=
  ∀ a ∈ m.support, grade a = target

noncomputable def columnExponent {edges : ℕ} (parent : Parents edges) (σ : State edges) :
    Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (column parent σ)

end RegularCubic
-- END SHARED DEFINITIONS
