module

public import Mathlib

@[expose] public section

namespace GMIQuartet

open scoped BigOperators

abbrev Pair (k : ℕ) := Fin k × Fin k
abbrev Pattern (k : ℕ) := Pair k × Pair k
abbrev Square (k : ℕ) (K : Type*) := Matrix (Fin k) (Fin k) K

def visible {k : ℕ} (x : Pattern k) : Prop :=
  ¬ (x.1.1 = x.1.2 ∧ x.2.1 = x.2.2 ∧ x.1.1 = x.2.1)

abbrev Visible (k : ℕ) := {x : Pattern k // visible x}
abbrev ObservedRing (k : ℕ) := MvPolynomial (Visible k) ℂ
abbrev FullRing (k : ℕ) := MvPolynomial (Pattern k) ℂ

noncomputable def observed {k : ℕ} {K : Type*} [Zero K] (p : Visible k → K)
    (r c : Pair k) : K := by
  classical
  exact if h : visible (r,c) then p ⟨(r,c), h⟩ else 0

def pivotPair {k : ℕ} (i : Fin k) : Pair k :=
  (i, ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

def pivot {k : ℕ} {K : Type*} (q : Matrix (Pair k) (Pair k) K) : Square k K :=
  fun i j => q (pivotPair i) (pivotPair j)

def leftFrame {k : ℕ} {K : Type*} (q : Matrix (Pair k) (Pair k) K) (j : Fin k) : Square k K :=
  fun a b => q (a,b) (pivotPair j)

def rightFrame {k : ℕ} {K : Type*} (q : Matrix (Pair k) (Pair k) K) (j : Fin k) : Square k K :=
  fun a b => q (pivotPair j) (a,b)

noncomputable def edgeEquation {k : ℕ} {K : Type*} [CommRing K]
    (q : Matrix (Pair k) (Pair k) K) (r c : Pair k) : K :=
  (pivot q).det * q r c - ∑ i : Fin k, ∑ j : Fin k,
    q r (pivotPair i) * (pivot q).adjugate i j * q (pivotPair j) c

noncomputable def commEquation {k : ℕ} {K : Type*} [CommRing K] [NeZero k]
    (M : Fin k → Square k K) (j : Fin k) : Square k K :=
  M 1 * (M 0).adjugate * M j - M j * (M 0).adjugate * M 1

/-- The monic characteristic-polynomial discriminant as a signed Sylvester determinant. -/
noncomputable def matrixDiscriminant {k : ℕ} {K : Type*} [CommRing K]
    (A : Square k K) : K := by
  let p := A.charpoly
  exact (-1) ^ (k * (k-1) / 2) * Matrix.det (fun r c : Fin (2*k-1) =>
    if r.val < k-1 then
      if r.val ≤ c.val ∧ c.val ≤ r.val+k then p.coeff (k-(c.val-r.val)) else 0
    else
      let j := r.val-(k-1)
      if j ≤ c.val ∧ c.val ≤ j+(k-1) then p.derivative.coeff (k-1-(c.val-j)) else 0)

noncomputable def denominator {k : ℕ} {K : Type*} [CommRing K] [NeZero k]
    (q : Matrix (Pair k) (Pair k) K) : K :=
  let S := leftFrame q
  let T := rightFrame q
  (pivot q).det * (S 0).det * (T 0).det *
    matrixDiscriminant (S 1 * (S 0).adjugate) *
    matrixDiscriminant (T 1 * (T 0).adjugate)

noncomputable def generators (k : ℕ) [NeZero k] : Set (ObservedRing k) :=
  let q : Matrix (Pair k) (Pair k) (ObservedRing k) := observed MvPolynomial.X
  {f | (∃ r c : Pair k, visible (r,c) ∧ r ∉ Set.range (pivotPair (k := k)) ∧
      c ∉ Set.range (pivotPair (k := k)) ∧ f = edgeEquation q r c) ∨
    ∃ j a b : Fin k, 2 ≤ j.val ∧
      (f = commEquation (leftFrame q) j a b ∨ f = commEquation (rightFrame q) j a b)}

noncomputable def selectedIdeal (k : ℕ) [NeZero k] : Ideal (ObservedRing k) :=
  Ideal.span (generators k)

noncomputable def delta (k : ℕ) [NeZero k] : ObservedRing k :=
  denominator (observed MvPolynomial.X)

noncomputable def model {k : ℕ} (A B W C D : Square k ℂ) (x : Pattern k) : ℂ :=
  ∑ i : Fin k, ∑ j : Fin k, A x.1.1 i * B x.1.2 i * W i j * C x.2.1 j * D x.2.2 j

noncomputable def mixture {k : ℕ} (A B W C D : Square k ℂ) (w : Fin k → ℂ)
    (x : Pattern k) : ℂ := by
  classical
  exact model A B W C D x + (if visible x then 0 else w x.1.1)

noncomputable def vanishingIdeal {α : Type*} (points : Set (α → ℂ)) :
    Ideal (MvPolynomial α ℂ) :=
  ⨅ x : points, RingHom.ker (MvPolynomial.eval x.val)

noncomputable def projectedIdeal (k : ℕ) : Ideal (ObservedRing k) :=
  vanishingIdeal {x | ∃ A B W C D : Square k ℂ, x = fun i => model A B W C D i.val}

noncomputable def fullIdeal (k : ℕ) : Ideal (FullRing k) :=
  vanishingIdeal {x | ∃ (A B W C D : Square k ℂ) (w : Fin k → ℂ), x = mixture A B W C D w}

noncomputable def normalizedIdeal (k : ℕ) : Ideal (FullRing k) :=
  vanishingIdeal {x | (∑ i, x i) = 1 ∧
    ∃ (A B W C D : Square k ℂ) (w : Fin k → ℂ), x = mixture A B W C D w}

noncomputable def normalization (k : ℕ) : FullRing k :=
  1 - ∑ x : Pattern k, MvPolynomial.X x

noncomputable def visibleInclusion (k : ℕ) : ObservedRing k →+* FullRing k :=
  (MvPolynomial.rename (fun x : Visible k => x.val)).toRingHom

noncomputable def auxiliaryInclusion (k : ℕ) : ObservedRing k →+* MvPolynomial (Option (Visible k)) ℂ :=
  (MvPolynomial.rename (fun x : Visible k => (some x : Option (Visible k)))).toRingHom

noncomputable def auxiliaryIdeal (k : ℕ) [NeZero k] : Ideal (MvPolynomial (Option (Visible k)) ℂ) :=
  Ideal.span ((auxiliaryInclusion k) '' generators k ∪
    {1 - MvPolynomial.X none * auxiliaryInclusion k (delta k)})

def inputDegree (k : ℕ) : ℕ := 3*k + 2*k^2*(k-1) + 1

def macaulayTable (b : ℕ) : ℕ → List ℕ
  | 0 => [b^2 + 2*b, 2*b]
  | m+1 =>
      let old := macaulayTable b m
      (2 + Nat.choose (old.headD 0) 2 +
        ∑ r ∈ Finset.Icc 2 (old.length-1), Nat.choose (old[r]?.getD 0) (r+2)) :: old

def generatorBound (k : ℕ) : ℕ :=
  (macaulayTable (inputDegree k) (k^4-k+2-3)).headD 0

noncomputable def observedMinors (k : ℕ) : Set (ObservedRing k) :=
  {f | ∃ r c : Fin (k+1) ↪ Pair k,
    (∀ i j, visible (r i,c j)) ∧
    f = Matrix.det (fun i j => observed MvPolynomial.X (r i) (c j))}

noncomputable def exampleFlattening {k : ℕ} (r c : Pair k) : ℂ :=
  if c = pivotPair c.1 then
    ((if r = pivotPair r.1 then ((r.1.val+1 : ℕ) : ℂ) ^ c.1.val else 0) +
      if r.1.val = 0 ∧ r.2.val = 2 % k ∧ c.1.val = 2 then 1 else 0)
  else 0

end GMIQuartet

namespace GMIQuartetChallenge

open GMIQuartet
open scoped BigOperators

/-- Lemma 2, the centralizer of a matrix with a cyclic vector over a commutative ring. -/
theorem cyclic_centralizer {k : ℕ} {K : Type*} [CommRing K]
    (B : Square k K) (v : Fin k → K)
    (hV : IsUnit (Matrix.det (fun r i : Fin k => (B ^ i.val).mulVec v r)))
    (Z : Square k K) :
    Z * B = B * Z ↔ ∃! c : Fin k → K, Z = ∑ i : Fin k, c i • B ^ i.val := by
  sorry

/-- Theorem 1, global equality of ideals after saturation. -/
theorem projected_saturation (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    (projectedIdeal k).IsPrime ∧ delta k ∉ projectedIdeal k ∧
    ∀ f : ObservedRing k, f ∈ projectedIdeal k ↔
      ∃ m : ℕ, delta k ^ m * f ∈ selectedIdeal k := by
  sorry

/-- Theorem 1, extension to the homogeneous ideal and stochastic normalization. -/
theorem full_and_normalized (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    fullIdeal k = (projectedIdeal k).map (visibleInclusion k) ∧
    normalizedIdeal k = fullIdeal k ⊔ Ideal.span {normalization k} := by
  sorry

/-- Corollary 4, elimination of the single inverse variable and a generation degree bound. -/
theorem finite_generators (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    projectedIdeal k = (auxiliaryIdeal k).comap (auxiliaryInclusion k) ∧
    projectedIdeal k = Ideal.span {f : ObservedRing k |
      f ∈ projectedIdeal k ∧ f.totalDegree ≤ generatorBound k} := by
  sorry

/-- Theorem 5, a point in the pivot chart passing all rank-minor tests alone. -/
theorem rank_minors_insufficient (k : ℕ) [NeZero k] (hk : 3 ≤ k) :
    let point := fun i : Visible k => exampleFlattening i.val.1 i.val.2
    MvPolynomial.eval point (delta k) ≠ 0 ∧
    (∀ f ∈ observedMinors k, MvPolynomial.eval point f = 0) ∧
    ∃ f ∈ projectedIdeal k, MvPolynomial.eval point f ≠ 0 := by
  sorry

end GMIQuartetChallenge
