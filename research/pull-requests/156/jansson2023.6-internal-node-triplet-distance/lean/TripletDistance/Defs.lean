import Mathlib

/-!
Finite-set specification of the counting identities in Bansal--Dong--Fernandez-
Baca (2011), Section 7. Internal vertices and leaf vertices are distinct types.
The theorems in Sparse prove that the dense formulas equal the formulas that
visit internal children only. No counting-equivalence proposition is assumed.
The interpretation of the dense formulas as rooted-tree triplet counts is the
published background stated explicitly in the paper.
-/
namespace TripletDistance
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

end TripletDistance
