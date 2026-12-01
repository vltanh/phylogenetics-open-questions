module
public import Mathlib
public section

namespace CappedRF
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

namespace CappedRFChallenge
open CappedRF
open scoped BigOperators

theorem cornerBinary {d : ℕ} (hd : 0 < d) (x : Assignment d) :
    Binary (cube x) := by
  sorry

theorem cornerDistance {d : ℕ} (hd : 0 < d) (a x : Assignment d) :
    rf (cube x) (cube a) = (d : ℤ) - dot a x := by
  sorry

theorem roundDecision {m d : ℕ} (hd : 0 < d) (A : Fin m → Assignment d)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (C : ℝ) (hC : 0 < C)
    (T : Family d) (hT : Hierarchy T) :
    ∃ x : Assignment d, weightedLoss (fun i => cube (A i)) w C (cube x) ≤
      weightedLoss (fun i => cube (A i)) w C T := by
  sorry

theorem pairedScore {m d : ℕ} (hd : 0 < d) (A : Fin m → Assignment d)
    (x : Assignment d) :
    pairLoss A (cube x) = 2 * (m : ℤ) * d - ∑ i, |dot (A i) x| := by
  sorry

theorem decisionEquivalence {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (A : Fin m → Assignment d) (h : ℤ) (binaryOnly : Bool) :
    (∃ T : Family d, (if binaryOnly then Binary T else Hierarchy T) ∧
      pairLoss A T ≤ 2 * (m : ℤ) * d - h) ↔
    ∃ (u : Assignment m) (x : Assignment d), h ≤ bilinear A u x := by
  sorry

theorem maximalOptimum {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hα : 3 ≤ Fintype.card α) (trees : Fin r → Finset (Finset α))
    (htrees : ∀ i, Hierarchy (trees i)) (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i)
    (C : ℝ) (hC : 0 < C) :
    ∃ T : Finset (Finset α), Binary T ∧
      MaximalObserved (observed trees) (T ∩ observed trees) ∧
      ∀ V, Binary V → weightedLoss trees w C T ≤ weightedLoss trees w C V := by
  sorry

end CappedRFChallenge
