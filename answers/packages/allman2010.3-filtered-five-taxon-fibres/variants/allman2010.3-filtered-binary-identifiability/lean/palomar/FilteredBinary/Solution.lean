module

public import FilteredBinary.Main

@[expose] public section

namespace FilteredBinaryChallenge

open FilteredBinary

theorem pairMass_formula (e : Edges) (i : Fin 10) :
    pairMass e i = weight (coordinates e) i / 32 := by
  exact FilteredBinary.pairMass_formula e i

theorem exact_fiber (q q' : Coordinates) (hq : Admissible q) (hq' : Admissible q') :
    coordinateObservation q' = coordinateObservation q ↔
      ∃ z : ℝ, 1 < z ∧ 1 < fiberY q z ∧ q' = fiber q z := by
  exact FilteredBinary.exact_fiber q q' hq hq'

theorem fiber_admissible_iff (q : Coordinates) (hq : Admissible q) (z : ℝ)
    (hz : 1 < z) (hw : 1 < fiberY q z) :
    Admissible (fiber q z) ↔
      s q < z ∧ r q < fiberY q z ∧
      r q*s q+t q < r q*z+s q*fiberY q z ∧
      s q*t q+fiberY q z-r q < (t q+h q)*z ∧
      r q*t q+z-s q < (t q-h q)*fiberY q z := by
  exact FilteredBinary.fiber_admissible_iff q hq z hz hw

theorem positive_dimensional_fiber (e : Edges) (he : ValidEdges e) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z - X (coordinates e)| < ε →
      ValidEdges (realize (fiber (coordinates e) z)) ∧
      observation (realize (fiber (coordinates e) z)) = observation e ∧
      (z ≠ X (coordinates e) → realize (fiber (coordinates e) z) ≠ e) := by
  exact FilteredBinary.positive_dimensional_fiber e he

theorem generic_exact_fiber (q : Edges) (hq : ValidEdges q)
    (p : GenericEdges) (hp : ValidGenericEdges p) :
    genericObservation p = observation q ↔
      ∃ z : ℝ, 1 < z ∧ 1 < fiberY (coordinates q) z ∧
        Admissible (fiber (coordinates q) z) ∧
        p = embed (realize (fiber (coordinates q) z)) := by
  exact FilteredBinary.generic_exact_fiber q hq p hp

theorem single_pairMass_formula (p : GenericEdges) (hl : p.a = p.b) (i : Fin 10) :
    genericPairMass p i = Single.weight (Single.coordinates p) i / 32 := by
  exact FilteredBinary.Single.pairMass_formula p hl i

theorem single_recover_X (q : Single.Coordinates) (hq : Single.Admissible q)
    (hd : Single.determinant q ≠ 0) :
    Single.X q = (Single.s q * (Single.k q * Single.r q + Single.delta q * Single.t q) -
      Single.k q * Single.h q) / (Single.r q * Single.determinant q) := by
  exact FilteredBinary.Single.recover_X q hq hd

theorem single_generic_exact_fiber (p : GenericEdges) (hp : ValidGenericEdges p)
    (hl : p.a = p.b) (q : GenericEdges) (hq : ValidGenericEdges q) :
    genericObservation q = genericObservation p ↔
      ∃ z : ℝ, 1 < z ∧ 1 < Single.fiberY (Single.coordinates p) z ∧
        Single.Admissible (Single.fiber (Single.coordinates p) z) ∧
        q = Single.realize (Single.fiber (Single.coordinates p) z) := by
  exact FilteredBinary.Single.generic_exact_fiber p hp hl q hq

theorem single_positive_dimensional_fiber (p : GenericEdges) (hp : ValidGenericEdges p)
    (hl : p.a = p.b) (hd : Single.determinant (Single.coordinates p) = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z - Single.X (Single.coordinates p)| < ε →
      ValidGenericEdges (Single.realize (Single.fiber (Single.coordinates p) z)) ∧
      genericObservation (Single.realize (Single.fiber (Single.coordinates p) z)) = genericObservation p ∧
      (z ≠ Single.X (Single.coordinates p) → Single.realize (Single.fiber (Single.coordinates p) z) ≠ p) := by
  exact FilteredBinary.Single.positive_dimensional_fiber p hp hl hd

theorem cherry_exception_classification (p : GenericEdges) (hp : ValidGenericEdges p)
    (heq : p.a = p.b ∨ p.d = p.e) :
    Identifiable p ↔
      (p.a = p.b ∧ p.d ≠ p.e ∧ p.a*p.u*(1+p.c^2) ≠ p.c*(1+p.a^2)) ∨
      (p.d = p.e ∧ p.a ≠ p.b ∧ p.d*p.v*(1+p.c^2) ≠ p.c*(1+p.d^2)) := by
  exact FilteredBinary.Single.cherry_exception_classification p hp heq

theorem single_fiber_admissible_iff_affine (q : Single.Coordinates) (hq : Single.Admissible q)
    (hd : Single.determinant q = 0) (z : ℝ) :
    (Single.Admissible (Single.fiber q z) ∧ 1 < z ∧ 1 < Single.fiberY q z) ↔
      ∀ i : Fin 10, 0 <
        (![z-1, Single.fiberY q z-1, z-Single.s q,
          Single.fiberY q z-Single.r q+Single.delta q,
          Single.fiberY q z-Single.r q-Single.delta q,
          Single.r q*z+Single.s q*Single.fiberY q z-Single.r q*Single.s q-
            Single.t q-Single.k q+Single.s q*Single.delta q,
          (Single.t q+Single.h q+Single.k q+Single.s q*Single.delta q)*z-
            Single.s q*(Single.t q+Single.k q)-Single.fiberY q z+Single.r q-Single.delta q,
          (Single.t q+Single.k q-Single.h q)*Single.fiberY q z+
            (Single.delta q*(Single.r q+Single.delta q)-1)*z+Single.s q-
            (Single.r q+Single.delta q)*(Single.t q+Single.k q),
          (1-Single.delta q)*Single.fiberY q z-Single.r q,
          (1+Single.delta q)*Single.fiberY q z-Single.r q] : Fin 10 → ℝ) i := by
  exact FilteredBinary.Single.fiber_admissible_iff_affine q hq hd z

theorem single_fiber_domain_interpolation (q : Single.Coordinates) (hq : Single.Admissible q)
    (hd : Single.determinant q = 0) (a b θ : ℝ)
    (ha : Single.Admissible (Single.fiber q a) ∧ 1 < a ∧ 1 < Single.fiberY q a)
    (hb : Single.Admissible (Single.fiber q b) ∧ 1 < b ∧ 1 < Single.fiberY q b)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Single.Admissible (Single.fiber q ((1-θ)*a+θ*b)) ∧
      1 < (1-θ)*a+θ*b ∧ 1 < Single.fiberY q ((1-θ)*a+θ*b) := by
  exact FilteredBinary.Single.fiber_domain_interpolation q hq hd a b θ ha hb hθ hθ1


end FilteredBinaryChallenge
