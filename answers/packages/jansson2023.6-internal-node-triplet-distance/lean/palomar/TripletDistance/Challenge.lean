import Mathlib

/-!
Finite-set specification of the counting identities in Bansal--Dong--Fernandez-
Baca (2011), Section 7. Internal vertices and leaf vertices are distinct types.
The theorems in Sparse prove that the dense formulas equal the formulas that
visit internal children only. No counting-equivalence proposition is assumed.
The interpretation of the dense formulas as rooted-tree triplet counts is the
published background stated explicitly in the paper.
-/
namespace TripletDistanceChallenge
open scoped BigOperators

variable {L I J : Type*} [DecidableEq L] [DecidableEq I] [DecidableEq J]

def mass (w : L → ℚ) (s : Finset L) : ℚ := ∑ x ∈ s, w x

def pair2 (w : L → ℚ) (s : Finset L) : ℚ :=
  mass w s ^ 2 - mass (fun x => w x ^ 2) s

structure ChildSet (I L : Type*) where
  internal : Finset I
  leaves : Finset L

def nodeCluster (C : I → Finset L) : Sum I L → Finset L
  | .inl i => C i
  | .inr x => {x}

def childSum (K : ChildSet I L) (f : Sum I L → ℚ) : ℚ :=
  (∑ i ∈ K.internal, f (.inl i)) + ∑ x ∈ K.leaves, f (.inr x)

def denseGamma2 (w : L → ℚ) (C : I → Finset L) (K : ChildSet I L)
    (X Y : Finset L) : ℚ :=
  pair2 w X * mass w Y -
  mass w Y * childSum K (fun a => pair2 w (X ∩ nodeCluster C a)) -
  2 * childSum K (fun a =>
    mass w (X ∩ nodeCluster C a) * mass w (Y ∩ nodeCluster C a) *
      (mass w X - mass w (X ∩ nodeCluster C a)))

def sparseGamma2 (w : L → ℚ) (C : I → Finset L) (K : ChildSet I L)
    (X Y : Finset L) : ℚ :=
  pair2 w X * mass w Y -
  mass w Y * (∑ a ∈ K.internal, pair2 w (X ∩ C a)) -
  2 * ∑ a ∈ K.internal,
    mass w (X ∩ C a) * mass w (Y ∩ C a) * (mass w X - mass w (X ∩ C a))

def densePair2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L) : ℚ :=
  pair2 w (U ∩ V) -
  childSum K (fun a => pair2 w (nodeCluster C a ∩ V)) -
  childSum H (fun b => pair2 w (U ∩ nodeCluster D b)) +
  childSum K (fun a => childSum H (fun b =>
    pair2 w (nodeCluster C a ∩ nodeCluster D b)))

def sparsePair2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L) : ℚ :=
  pair2 w (U ∩ V) -
  (∑ a ∈ K.internal, pair2 w (C a ∩ V)) -
  (∑ b ∈ H.internal, pair2 w (U ∩ D b)) +
  ∑ a ∈ K.internal, ∑ b ∈ H.internal, pair2 w (C a ∩ D b)

def denseMixed2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L) : ℚ :=
  denseGamma2 w D H (U ∩ V) (V \ U) -
  childSum K (fun a => denseGamma2 w D H (nodeCluster C a ∩ V) (V \ U))

def sparseMixed2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L) : ℚ :=
  sparseGamma2 w D H (U ∩ V) (V \ U) -
  ∑ a ∈ K.internal, sparseGamma2 w D H (C a ∩ V) (V \ U)

def atomTable [Fintype L] (p : L → I) (q : L → J) (f : L → ℚ)
    (a : I) (b : J) : ℚ :=
  ∑ x, if p x = a then (if q x = b then f x else 0) else 0

def zetaTable [Fintype I] [Fintype J] (g : I → ℚ) (h : J → ℚ)
    (A : I → J → ℚ) : ℚ := ∑ a, g a * ∑ b, h b * A a b

def internalChildren [Fintype I] (root : I) (parent : I → I) (u : I) : Finset I :=
  (Finset.univ.erase root).filter fun a => parent a = u

def loopCharge [Fintype I] [Fintype J] (d : I → ℕ) (e : J → ℕ) : ℕ :=
  ∑ u, ∑ v, (1 + d u) * (1 + e v)

end TripletDistanceChallenge

namespace TripletDistanceChallenge
open scoped BigOperators
variable {L I J : Type*} [DecidableEq L] [DecidableEq I] [DecidableEq J]

theorem pair2_subset_singleton (w : L → ℚ) (s : Finset L) (a : L)
    (h : s ⊆ {a}) : pair2 w s = 0 := by
  sorry

theorem singleton_cross_zero (w : L → ℚ) (X Y : Finset L)
    (h : Disjoint X Y) (a : L) :
    mass w (X ∩ {a}) * mass w (Y ∩ {a}) = 0 := by
  sorry

theorem gamma2_sparse (w : L → ℚ) (C : I → Finset L) (K : ChildSet I L)
    (X Y : Finset L) (h : Disjoint X Y) :
    denseGamma2 w C K X Y = sparseGamma2 w C K X Y := by
  sorry

theorem gamma2_subset_singleton (w : L → ℚ) (C : I → Finset L)
    (K : ChildSet I L) (X Y : Finset L) (a : L) (h : X ⊆ {a}) :
    denseGamma2 w C K X Y = 0 := by
  sorry

theorem pair2_sparse (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L) :
    densePair2 w C D K H U V = sparsePair2 w C D K H U V := by
  sorry

theorem mixed2_sparse (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L)
    (hsub : ∀ a ∈ K.internal, C a ⊆ U) :
    denseMixed2 w C D K H U V = sparseMixed2 w C D K H U V := by
  sorry

theorem sparse_counting_transformation (w : L → ℚ)
    (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L)
    (hC : ∀ a ∈ K.internal, C a ⊆ U)
    (hD : ∀ b ∈ H.internal, D b ⊆ V) :
    (densePair2 w C D K H U V,
      denseMixed2 w C D K H U V,
      denseMixed2 w D C H K V U) =
    (sparsePair2 w C D K H U V,
      sparseMixed2 w C D K H U V,
      sparseMixed2 w D C H K V U) := by
  sorry

end TripletDistanceChallenge

namespace TripletDistanceChallenge
open scoped BigOperators

variable {L I J : Type*} [Fintype L] [Fintype I] [Fintype J]
  [DecidableEq L] [DecidableEq I] [DecidableEq J]

theorem double_zeta_atoms (p : L → I) (q : L → J) (f : L → ℚ)
    (g : I → ℚ) (h : J → ℚ) :
    zetaTable g h (atomTable p q f) = ∑ x, g (p x) * h (q x) * f x := by
  sorry

theorem subtree_intersection_from_parents (p : L → I) (q : L → J)
    (A : I → Prop) (B : J → Prop) [DecidablePred A] [DecidablePred B]
    (f : L → ℚ) :
    zetaTable (fun a => if A a then 1 else 0)
      (fun b => if B b then 1 else 0) (atomTable p q f) =
    ∑ x, if A (p x) ∧ B (q x) then f x else 0 := by
  sorry

theorem internal_child_sum (root : I) (parent : I → I) :
    (∑ u, (internalChildren root parent u).card) = Fintype.card I - 1 := by
  sorry

theorem loop_charge_product (d : I → ℕ) (e : J → ℕ) :
    loopCharge d e =
      (Fintype.card I + ∑ u, d u) * (Fintype.card J + ∑ v, e v) := by
  sorry

theorem internal_loop_charge (root1 : I) (root2 : J)
    (p : I → I) (q : J → J) :
    loopCharge (fun u => (internalChildren root1 p u).card)
      (fun v => (internalChildren root2 q v).card) =
    (2 * Fintype.card I - 1) * (2 * Fintype.card J - 1) := by
  sorry

theorem internal_loop_bound (root1 : I) (root2 : J)
    (p : I → I) (q : J → J) :
    loopCharge (fun u => (internalChildren root1 p u).card)
      (fun v => (internalChildren root2 q v).card) ≤
      4 * Fintype.card I * Fintype.card J := by
  sorry

end TripletDistanceChallenge

namespace TripletDistanceChallenge
open scoped BigOperators
variable {L : Type*} [DecidableEq L]

theorem pair2_ordered (w : L → ℚ) (s : Finset L) :
    pair2 w s = ∑ a ∈ s, ∑ b ∈ s, if a ≠ b then w a * w b else 0 := by
  sorry

theorem weighted_singleton_elision (w : L → ℚ) (X Y : Finset L)
    (h : Disjoint X Y) (a : L) :
    mass w Y * pair2 w (X ∩ {a}) +
      2 * mass w (X ∩ {a}) * mass w (Y ∩ {a}) *
        (mass w X - mass w (X ∩ {a})) = 0 := by
  sorry

end TripletDistanceChallenge

namespace TripletDistanceChallenge
open scoped BigOperators
variable {L I J : Type*} [Fintype L] [Fintype I] [Fintype J]
  [DecidableEq L] [DecidableEq I] [DecidableEq J]

def sharedDense2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L) : ℚ :=
  ∑ u, ∑ v, densePair2 w C D (K u) (H v) (C u) (D v) *
    mass w (Finset.univ \ (C u ∪ D v))

def sharedSparse2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L) : ℚ :=
  ∑ u, ∑ v, sparsePair2 w C D (K u) (H v) (C u) (D v) *
    mass w (Finset.univ \ (C u ∪ D v))

def mixedDense2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L) : ℚ :=
  ∑ u, ∑ v, denseMixed2 w C D (K u) (H v) (C u) (D v)

def mixedSparse2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L) : ℚ :=
  ∑ u, ∑ v, sparseMixed2 w C D (K u) (H v) (C u) (D v)

theorem shared_total_sparse (w : L → ℚ)
    (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L) :
    sharedDense2 w C D K H = sharedSparse2 w C D K H := by
  sorry

theorem mixed_total_sparse (w : L → ℚ)
    (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L)
    (hC : ∀ u a, a ∈ (K u).internal → C a ⊆ C u) :
    mixedDense2 w C D K H = mixedSparse2 w C D K H := by
  sorry

theorem parametric_sparse (w : L → ℚ)
    (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L)
    (hC : ∀ u a, a ∈ (K u).internal → C a ⊆ C u)
    (hD : ∀ v b, b ∈ (H v).internal → D b ⊆ D v)
    (resolvedFirst2 penalty : ℚ) :
    resolvedFirst2 - sharedDense2 w C D K H +
        (penalty - 1) * mixedDense2 w C D K H +
        penalty * mixedDense2 w D C H K =
    resolvedFirst2 - sharedSparse2 w C D K H +
        (penalty - 1) * mixedSparse2 w C D K H +
        penalty * mixedSparse2 w D C H K := by
  sorry

theorem all_three_passes_bound (root1 : I) (root2 : J)
    (p : I → I) (q : J → J) :
    3 * loopCharge (fun u => (internalChildren root1 p u).card)
      (fun v => (internalChildren root2 q v).card) ≤
      12 * Fintype.card I * Fintype.card J := by
  sorry

end TripletDistanceChallenge
