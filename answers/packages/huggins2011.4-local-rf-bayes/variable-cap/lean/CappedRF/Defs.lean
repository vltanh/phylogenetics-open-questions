module
public import Mathlib
@[expose] public noncomputable section

namespace CappedRF
open scoped Classical
open scoped BigOperators

/-- Anchor s and the three taxa at each site. The additional outgroup is implicit. -/
abbrev Taxa (d : ℕ) := Option (Fin d × Fin 3)
abbrev Family (d : ℕ) := Finset (Finset (Taxa d))
abbrev Assignment (d : ℕ) := Fin d → Bool

def Hierarchy {α : Type*} [Fintype α] [DecidableEq α] (T : Finset (Finset α)) : Prop :=
  (∀ S ∈ T, 2 ≤ S.card ∧ S ≠ Finset.univ) ∧
  ∀ S ∈ T, ∀ U ∈ T, S ⊆ U ∨ U ⊆ S ∨ Disjoint S U

def Binary {α : Type*} [Fintype α] [DecidableEq α] (T : Finset (Finset α)) : Prop :=
  Hierarchy T ∧ T.card + 2 = Fintype.card α

def triple {d : ℕ} (j : Fin d) : Finset (Taxa d) :=
  {some (j, 0), some (j, 1), some (j, 2)}

def cherry {d : ℕ} (j : Fin d) (b : Bool) : Finset (Taxa d) :=
  {some (j, 0), some (j, if b then 1 else 2)}

def backbonePrefix {d : ℕ} (k : Fin d) : Finset (Taxa d) :=
  insert none ((Finset.univ.filter (fun j : Fin d => j < k)).biUnion triple)

def backbone (d : ℕ) : Family d :=
  Finset.univ.image triple ∪
    ((Finset.univ.filter (fun k : Fin d => 0 < k.val)).image backbonePrefix)

def cube {d : ℕ} (x : Assignment d) : Family d :=
  backbone d ∪ Finset.univ.image (fun j => cherry j (x j))

def rf {α : Type*} [DecidableEq α] (T U : Finset (Finset α)) : ℤ :=
  ((T \ U).card : ℤ) + ((U \ T).card : ℤ)

noncomputable def weightedLoss {α : Type*} [DecidableEq α] {r : ℕ}
    (trees : Fin r → Finset (Finset α)) (weights : Fin r → ℝ)
    (cap : ℝ) (T : Finset (Finset α)) : ℝ :=
  ∑ i, weights i * min cap (rf T (trees i) : ℝ)

abbrev PartialAssignment (d : ℕ) := Fin d → Option Bool

def partialCube {d : ℕ} (x : PartialAssignment d) : Family d :=
  backbone d ∪ ((Finset.univ.filter fun p : Fin d × Bool => x p.1 = some p.2).image
    fun p => cherry p.1 p.2)

def coordinateCost (a : Bool) (x : Option Bool) : ℤ :=
  (if x = some a then 0 else 1) + if x = none ∨ x = some a then 0 else 1

def partialDistance {d : ℕ} (a : Assignment d) (x : PartialAssignment d) : ℤ :=
  ∑ j, coordinateCost (a j) (x j)

def partialLoss {m d : ℕ} (A : Fin m → Assignment d) (w : Fin m → ℝ)
    (C : ℝ) (x : PartialAssignment d) : ℝ :=
  ∑ i, w i * min C (partialDistance (A i) x : ℝ)

def sign (b : Bool) : ℤ := if b then 1 else -1

def dot {d : ℕ} (a x : Assignment d) : ℤ :=
  ∑ j, sign (a j) * sign (x j)

def pairLoss {m d : ℕ} (A : Fin m → Assignment d) (T : Family d) : ℤ :=
  ∑ i, (min (d : ℤ) (rf T (cube (A i))) +
    min (d : ℤ) (rf T (cube (fun j => !(A i j)))))

def bilinear {m d : ℕ} (A : Fin m → Assignment d) (u : Assignment m)
    (x : Assignment d) : ℤ :=
  ∑ i, sign (u i) * dot (A i) x

def observed {α : Type*} [DecidableEq α] {r : ℕ}
    (trees : Fin r → Finset (Finset α)) : Finset (Finset α) :=
  Finset.univ.biUnion trees

def MaximalObserved {α : Type*} [Fintype α] [DecidableEq α]
    (U M : Finset (Finset α)) : Prop :=
  M ⊆ U ∧ Hierarchy M ∧ ∀ V, M ⊆ V → V ⊆ U → Hierarchy V → V = M

end CappedRF
