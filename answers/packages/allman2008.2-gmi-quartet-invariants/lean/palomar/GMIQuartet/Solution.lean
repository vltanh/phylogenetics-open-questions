module
public import GMIQuartet.Witness

public section

namespace GMIQuartetChallenge
open GMIQuartet
open scoped BigOperators Matrix

theorem cyclic_centralizer {k : ℕ} {K : Type*} [CommRing K]
    (B : Square k K) (v : Fin k → K)
    (hV : IsUnit (Matrix.det (fun r i : Fin k => (B ^ i.val).mulVec v r)))
    (Z : Square k K) :
    Z * B = B * Z ↔ ∃! c : Fin k → K, Z = ∑ i : Fin k, c i • B ^ i.val := by
  exact GMIQuartet.cyclic_centralizer B v hV Z

theorem normalized_rank_completion {k : ℕ} {K : Type*} [CommRing K]
    (q : Matrix (Pair k) (Pair k) K) (r c : Pair k)
    (hd : IsUnit (pivot q).det) (h : edgeEquation q r c = 0) :
    q r c = ∑ i : Fin k, ∑ j : Fin k, q r (pivotPair i) * (pivot q)⁻¹ i j * q (pivotPair j) c := by
  exact GMIQuartet.normalized_rank_completion q r c hd h

theorem projectedIdeal_prime (k : ℕ) : (projectedIdeal k).IsPrime := by
  exact GMIQuartet.projectedIdeal_prime k

theorem completion_of_projection {k : ℕ} (A B W C D : Square k ℂ) (x : Pattern k → ℂ) :
    (∀ i : Visible k, x i.val = model A B W C D i.val) ↔
      ∃ w, x = mixture A B W C D w := by
  exact GMIQuartet.completion_of_projection A B W C D x

theorem generators_vanish (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    selectedIdeal k ≤ projectedIdeal k := by
  exact GMIQuartet.generators_vanish k hk

theorem auxiliary_elimination (k : ℕ) [NeZero k] (f : ObservedRing k) :
    f ∈ (auxiliaryIdeal k).comap (auxiliaryInclusion k) ↔
      ∃ m : ℕ, delta k ^ m * f ∈ selectedIdeal k := by
  exact GMIQuartet.auxiliary_elimination k f

theorem saturation_containment (k : ℕ) [NeZero k] (hk : 2 ≤ k)
    (hd : delta k ∉ projectedIdeal k) :
    (auxiliaryIdeal k).comap (auxiliaryInclusion k) ≤ projectedIdeal k := by
  exact GMIQuartet.saturation_containment k hk hd

theorem example_observed_minors_zero (k : ℕ) (f : ObservedRing k)
    (hf : f ∈ observedMinors k) :
    MvPolynomial.eval (fun x : Visible k => exampleFlattening x.val.1 x.val.2) f = 0 := by
  exact GMIQuartet.example_observed_minors_zero k f hf

theorem three_state_minors_insufficient :
    let x := fun i : Visible 3 => exampleFlattening i.val.1 i.val.2
    (∀ f ∈ observedMinors 3, MvPolynomial.eval x f = 0) ∧
      ∃ f ∈ projectedIdeal 3, MvPolynomial.eval x f ≠ 0 := by
  exact GMIQuartet.three_state_minors_insufficient

end GMIQuartetChallenge
