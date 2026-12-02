module

public import Mathlib

/-! The toric map sends a complete binary vertex labelling to its four transition counts.
The parent lists define a 19-vertex full binary tree and a full d-ary tree with 5d+1
vertices for each d at least three. The first statement checks the arities.
The two cubic-fiber statements describe the tuples on the face with zero 01 transitions.
The final statement gives the obstruction to degree-two generation in the original rings. -/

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

/-- For arity at least three, indices zero through four are the internal vertices. -/
def regularParents (d : ℕ) : Parents (5 * d) := fun e =>
  if e.val < 3 then 0
  else if e.val = 3 then 3
  else
    let k := e.val - 4
    if k < d - 3 then 0
    else if k < 2 * d - 3 then 1
    else if k < 3 * d - 3 then 2
    else if k < 4 * d - 4 then 3
    else 4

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
  MvPolynomial.eval₂Hom (RingHom.id 𝕜)
    (fun σ => ∏ i : Fin 4, (MvPolynomial.X i) ^ column parent σ i)

noncomputable def toricIdeal {edges : ℕ} (parent : Parents edges) (𝕜 : Type*) [Field 𝕜] :
    Ideal (Poly edges 𝕜) :=
  RingHom.ker (image parent 𝕜)

noncomputable def lowDegree {edges : ℕ} (parent : Parents edges) (𝕜 : Type*) [Field 𝕜] :
    Set (Poly edges 𝕜) :=
  {p | p ∈ toricIdeal parent 𝕜 ∧ ∀ m ∈ p.support, m.sum (fun _ exponent => exponent) ≤ 2}

end RegularCubic
-- END SHARED DEFINITIONS

namespace RegularCubicChallenge

open RegularCubic

theorem arities :
    WellFormed binaryParents 2 ∧ ∀ d ≥ 3, WellFormed (regularParents d) d := by
  sorry

theorem binary_fiber :
    cubicFiber binaryParents 2 6 9 =
      {((0, 0), (0, 0), (6, 9)), ((2, 3), (2, 3), (2, 3))} := by
  sorry

theorem regular_fiber (d : ℕ) (hd : 3 ≤ d) :
    cubicFiber (regularParents d) d 9 (9 * d - 3) =
      {t | t = ((3, 3*d-1), (3, 3*d-1), (3, 3*d-1)) ∨
        ∃ r : ℕ, r ≤ 2 ∧ t = ((0, 0), (4, 4*d-3+r), (5, 5*d-r))} := by
  sorry

theorem cubic_obstruction (𝕜 : Type*) [Field 𝕜] :
    Ideal.span (lowDegree binaryParents 𝕜) ≠ toricIdeal binaryParents 𝕜 ∧
      ∀ d ≥ 3, Ideal.span (lowDegree (regularParents d) 𝕜) ≠
        toricIdeal (regularParents d) 𝕜 := by
  sorry

end RegularCubicChallenge
