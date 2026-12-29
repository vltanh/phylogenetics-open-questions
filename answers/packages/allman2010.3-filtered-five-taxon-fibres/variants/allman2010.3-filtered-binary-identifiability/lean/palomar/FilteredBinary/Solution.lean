module

public import FilteredBinary.Rooted

@[expose] public section
namespace FilteredBinaryChallenge
open FilteredBinary

theorem genericMass_complement (p : GenericEdges) (i j k l m : Bool) :
    genericMass p (!i) (!j) (!k) (!l) (!m) = genericMass p i j k l m := by
  exact FilteredBinary.genericMass_complement p i j k l m

theorem left_cherry_contrast (p : GenericEdges) :
    genericPairMass p 2 + genericPairMass p 3 -
      (genericPairMass p 5 + genericPairMass p 6) =
        p.c * p.u * (p.a - p.b) * (p.d * p.e - 1) / 8 := by
  exact FilteredBinary.left_cherry_contrast p

theorem right_cherry_contrast (p : GenericEdges) :
    genericPairMass p 2 + genericPairMass p 5 -
      (genericPairMass p 3 + genericPairMass p 6) =
        p.c * p.v * (p.d - p.e) * (p.a * p.b - 1) / 8 := by
  exact FilteredBinary.right_cherry_contrast p

theorem left_cherry_identified {p : GenericEdges} (hp : ValidGenericEdges p) :
    genericObservation p 2 + genericObservation p 3 =
      genericObservation p 5 + genericObservation p 6 ↔ p.a = p.b := by
  exact FilteredBinary.left_cherry_identified hp

theorem right_cherry_identified {p : GenericEdges} (hp : ValidGenericEdges p) :
    genericObservation p 2 + genericObservation p 5 =
      genericObservation p 3 + genericObservation p 6 ↔ p.d = p.e := by
  exact FilteredBinary.right_cherry_identified hp

theorem symmetry_preserved {p q : GenericEdges}
    (hp : ValidGenericEdges p) (hq : ValidGenericEdges q)
    (hobs : genericObservation p = genericObservation q) :
    (p.a = p.b ↔ q.a = q.b) ∧ (p.d = p.e ↔ q.d = q.e) := by
  exact FilteredBinary.symmetry_preserved hp hq hobs

theorem single_coordinates_admissible (p : GenericEdges) (hp : ValidGenericEdges p) :
    Single.Admissible (Single.coordinates p) := by
  exact FilteredBinary.Single.coordinates_admissible p hp

theorem single_realize_valid (q : Single.Coordinates) (hq : Single.Interior q) : ValidGenericEdges (Single.realize q) := by
  exact FilteredBinary.Single.realize_valid q hq

theorem single_coordinates_realize (q : Single.Coordinates) (hq : Single.Admissible q) :
    Single.coordinates (Single.realize q) = q := by
  exact FilteredBinary.Single.coordinates_realize q hq

theorem single_realize_coordinates (p : GenericEdges) (hp : ValidGenericEdges p)
    (hl : p.a = p.b) : Single.realize (Single.coordinates p) = p := by
  exact FilteredBinary.Single.realize_coordinates p hp hl

theorem single_pairMass_formula (p : GenericEdges) (hl : p.a = p.b) (i : Fin 10) :
    genericPairMass p i = Single.weight (Single.coordinates p) i / 32 := by
  exact FilteredBinary.Single.pairMass_formula p hl i

theorem single_observation_formula (p : GenericEdges) (hl : p.a = p.b) (i : Fin 10) :
    genericObservation p i = Single.coordinateObservation (Single.coordinates p) i := by
  exact FilteredBinary.Single.observation_formula p hl i

theorem single_weight_pos (q : Single.Coordinates) (hq : Single.Admissible q) (i : Fin 10) :
    0 < Single.weight q i := by
  exact FilteredBinary.Single.weight_pos q hq i

theorem single_exact_fiber (q q' : Single.Coordinates) (hq : Single.Admissible q) (hq' : Single.Admissible q') :
    Single.coordinateObservation q'=Single.coordinateObservation q ↔
      ∃ z : ℝ, 1 < z ∧ 1 < Single.fiberY q z ∧ q'=Single.fiber q z := by
  exact FilteredBinary.Single.exact_fiber q q' hq hq'

theorem single_generic_exact_fiber (p : GenericEdges) (hp : ValidGenericEdges p)
    (hl : p.a = p.b) (q : GenericEdges) (hq : ValidGenericEdges q) :
    genericObservation q = genericObservation p ↔
      ∃ z : ℝ, 1 < z ∧ 1 < Single.fiberY (Single.coordinates p) z ∧
        Single.Admissible (Single.fiber (Single.coordinates p) z) ∧
        q = Single.realize (Single.fiber (Single.coordinates p) z) := by
  exact FilteredBinary.Single.generic_exact_fiber p hp hl q hq

theorem single_fiber_x_injective (q : Single.Coordinates) {z w : ℝ} (hz : 1 < z) (hw : 1 < w)
    (heq : (Single.fiber q z).x=(Single.fiber q w).x) : z=w := by
  exact FilteredBinary.Single.fiber_x_injective q hz hw heq

theorem single_compatible_chart_iff (R S T D K z w : ℝ) (hz : z+1 ≠ 0) (hw : w+1 ≠ 0) :
    Single.Compatible (Single.chart R S T D K z w) ↔ D*R*z+K*w=K*R+D*T := by
  exact FilteredBinary.Single.compatible_chart_iff R S T D K z w hz hw

theorem single_compatibility_relation (q : Single.Coordinates) (hq : Single.Admissible q) :
    Single.delta q*Single.r q*Single.X q+Single.k q*Single.Y q=Single.k q*Single.r q+Single.delta q*Single.t q := by
  exact FilteredBinary.Single.compatibility_relation q hq

theorem single_recover_X (q : Single.Coordinates) (hq : Single.Admissible q)
    (hd : Single.determinant q ≠ 0) :
    Single.X q = (Single.s q * (Single.k q * Single.r q + Single.delta q * Single.t q) -
      Single.k q * Single.h q) / (Single.r q * Single.determinant q) := by
  exact FilteredBinary.Single.recover_X q hq hd

theorem single_nondegenerate_injective (q q' : Single.Coordinates) (hq : Single.Admissible q)
    (hq' : Single.Admissible q') (hd : Single.determinant q ≠ 0)
    (heq : Single.coordinateObservation q'=Single.coordinateObservation q) : q'=q := by
  exact FilteredBinary.Single.nondegenerate_injective q q' hq hq' hd heq

theorem single_degenerate_compatible (q : Single.Coordinates) (hq : Single.Admissible q)
    (hd : Single.determinant q=0) (z : ℝ) (hz : 1 < z) (hw : 1 < Single.fiberY q z) :
    Single.Compatible (Single.fiber q z) := by
  exact FilteredBinary.Single.degenerate_compatible q hq hd z hz hw

theorem single_positive_dimensional_fiber (p : GenericEdges) (hp : ValidGenericEdges p)
    (hl : p.a = p.b) (hd : Single.determinant (Single.coordinates p) = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z - Single.X (Single.coordinates p)| < ε →
      ValidGenericEdges (Single.realize (Single.fiber (Single.coordinates p) z)) ∧
      genericObservation (Single.realize (Single.fiber (Single.coordinates p) z)) = genericObservation p ∧
      (z ≠ Single.X (Single.coordinates p) → Single.realize (Single.fiber (Single.coordinates p) z) ≠ p) := by
  exact FilteredBinary.Single.positive_dimensional_fiber p hp hl hd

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

theorem single_fiber_domain_isOpen (q : Single.Coordinates) (hq : Single.Admissible q)
    (hd : Single.determinant q=0) :
    IsOpen {z : ℝ | Single.Admissible (Single.fiber q z) ∧ 1 < z ∧ 1 < Single.fiberY q z} := by
  exact FilteredBinary.Single.fiber_domain_isOpen q hq hd

theorem single_fiber_domain_nonempty (q : Single.Coordinates) (hq : Single.Admissible q) :
    {z : ℝ | Single.Admissible (Single.fiber q z) ∧ 1 < z ∧ 1 < Single.fiberY q z}.Nonempty := by
  exact FilteredBinary.Single.fiber_domain_nonempty q hq

theorem single_fiber_domain_bounds (q : Single.Coordinates) (hq : Single.Admissible q)
    (hd : Single.determinant q=0) (z : ℝ) :
    (Single.Admissible (Single.fiber q z) ∧ 1 < z ∧ 1 < Single.fiberY q z) ↔
      ∀ i : Fin 10,
        let m := Single.affineFace q 1 i-Single.affineFace q 0 i
        let b := Single.affineFace q 0 i
        (0 < m → -b/m < z) ∧ (m < 0 → z < -b/m) ∧ (m=0 → 0 < b) := by
  exact FilteredBinary.Single.fiber_domain_bounds q hq hd z

theorem single_fiber_domain_interpolation (q : Single.Coordinates) (hq : Single.Admissible q)
    (hd : Single.determinant q = 0) (a b θ : ℝ)
    (ha : Single.Admissible (Single.fiber q a) ∧ 1 < a ∧ 1 < Single.fiberY q a)
    (hb : Single.Admissible (Single.fiber q b) ∧ 1 < b ∧ 1 < Single.fiberY q b)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Single.Admissible (Single.fiber q ((1-θ)*a+θ*b)) ∧
      1 < (1-θ)*a+θ*b ∧ 1 < Single.fiberY q ((1-θ)*a+θ*b) := by
  exact FilteredBinary.Single.fiber_domain_interpolation q hq hd a b θ ha hb hθ hθ1

theorem single_determinant_factor (p : GenericEdges) (hp : ValidGenericEdges p) :
    Single.determinant (Single.coordinates p)=
      2*p.v*(p.d-p.e)*(p.c*(1+p.a^2)-p.a*p.u*(1+p.c^2))/
        ((1-p.a^2)*(1-p.d*p.e)) := by
  exact FilteredBinary.Single.determinant_factor p hp

theorem cherry_exception_classification (p : GenericEdges) (hp : ValidGenericEdges p)
    (heq : p.a = p.b ∨ p.d = p.e) :
    Identifiable p ↔
      (p.a = p.b ∧ p.d ≠ p.e ∧ p.a*p.u*(1+p.c^2) ≠ p.c*(1+p.a^2)) ∨
      (p.d = p.e ∧ p.a ≠ p.b ∧ p.d*p.v*(1+p.c^2) ≠ p.c*(1+p.d^2)) := by
  exact FilteredBinary.Single.cherry_exception_classification p hp heq

theorem single_right_exact_fiber (p : GenericEdges) (hp : ValidGenericEdges p)
    (hr : p.d=p.e) (q : GenericEdges) (hq : ValidGenericEdges q) :
    genericObservation q=genericObservation p ↔
      ∃ z : ℝ, 1 < z ∧ 1 < Single.fiberY (Single.coordinates (cherryFlip p)) z ∧
        Single.Admissible (Single.fiber (Single.coordinates (cherryFlip p)) z) ∧
        q=cherryFlip (Single.realize (Single.fiber (Single.coordinates (cherryFlip p)) z)) := by
  exact FilteredBinary.Single.right_exact_fiber p hp hr q hq

theorem pairMass_formula (e : Edges) (i : Fin 10) :
    pairMass e i = weight (coordinates e) i / 32 := by
  exact FilteredBinary.pairMass_formula e i

theorem coordinates_admissible (e : Edges) (he : ValidEdges e) : Admissible (coordinates e) := by
  exact FilteredBinary.coordinates_admissible e he

theorem realize_valid (q : Coordinates) (hq : Admissible q) : ValidEdges (realize q) := by
  exact FilteredBinary.realize_valid q hq

theorem coordinates_realize (q : Coordinates) (hq : Admissible q) :
    coordinates (realize q) = q := by
  exact FilteredBinary.coordinates_realize q hq

theorem realize_coordinates (e : Edges) (he : ValidEdges e) :
    realize (coordinates e) = e := by
  exact FilteredBinary.realize_coordinates e he

theorem observation_formula (e : Edges) (i : Fin 10) :
    observation e i = coordinateObservation (coordinates e) i := by
  exact FilteredBinary.observation_formula e i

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

theorem balanced_iff (t x y : ℝ) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    Balanced t x y ↔ t * x < y ∧ t * y < x := by
  exact FilteredBinary.balanced_iff t x y ht hx hy

theorem root_split_unique (t x y l m : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hl : 0 < l) (hm : 0 < m) (hp : l * m = t) (he : l * x = m * y) :
    l = Real.sqrt (t * y / x) ∧ m = Real.sqrt (t * x / y) := by
  exact FilteredBinary.root_split_unique t x y l m hx hy hl hm hp he

theorem rooted_clock_iff (e : Edges) (he : ValidEdges e) (j : Placement) :
    RootedClock e j ↔ Clock (coordinates e) j := by
  exact FilteredBinary.rooted_clock_iff e he j

theorem clock_test (q : Coordinates) (hq : Admissible q) (z : ℝ)
    (hz : 1 < z) (hw : 1 < fiberY q z) (j : Placement) :
    Clock (fiber q z) j ↔ clockTest q z j := by
  exact FilteredBinary.clock_test q hq z hz hw j

theorem pendant_clock (p : GenericEdges) (hp : ValidGenericEdges p)
    (hc : (p.a = p.b ∧ p.d ≠ p.e ∧ p.a * p.u = p.c) ∨
      (p.d = p.e ∧ p.a ≠ p.b ∧ p.d * p.v = p.c)) :
    Identifiable p := by
  exact FilteredBinary.pendant_clock p hp hc

theorem side_clock_unique (q q' : Coordinates) (hq : Admissible q) (hq' : Admissible q')
    (i j : Placement) (hi : i ≠ .middle) (hj : j ≠ .middle)
    (hc : Clock q i) (hc' : Clock q' j)
    (he : coordinateObservation q' = coordinateObservation q) : q' = q := by
  exact FilteredBinary.side_clock_unique q q' hq hq' i j hi hj hc hc' he

theorem middle_clock_unique (q q' : Coordinates) (hq : Admissible q) (hq' : Admissible q')
    (hc : Clock q .middle) (hc' : Clock q' .middle)
    (he : coordinateObservation q' = coordinateObservation q) :
    q' = q ∨ FlatClock q := by
  exact FilteredBinary.middle_clock_unique q q' hq hq' hc hc' he

theorem clock_ray (q : Coordinates) (hq : Admissible q) (hc : FlatClock q) (z : ℝ) :
    (1 < z ∧ 1 < fiberY q z ∧ Admissible (fiber q z) ∧ Clock (fiber q z) .middle) ↔
    clockBound q < z := by
  exact FilteredBinary.clock_ray q hq hc z

theorem clock_ray_realization (e : Edges) (he : ValidEdges e) (hc : FlatClock (coordinates e))
    (z : ℝ) (hz : clockBound (coordinates e) < z) :
    ValidEdges (realize (fiber (coordinates e) z)) ∧
    FlatClock (coordinates (realize (fiber (coordinates e) z))) ∧
    observation (realize (fiber (coordinates e) z)) = observation e ∧
    X (coordinates (realize (fiber (coordinates e) z))) = z := by
  exact FilteredBinary.clock_ray_realization e he hc z hz

theorem flat_clock_fiber (q q' : Coordinates) (hq : Admissible q) (hq' : Admissible q')
    (hc : FlatClock q) (j : Placement) (hc' : Clock q' j)
    (he : coordinateObservation q' = coordinateObservation q) :
    j = .middle ∧ FlatClock q' ∧
      ∃ z, clockBound q < z ∧ q' = fiber q z := by
  exact FilteredBinary.flat_clock_fiber q q' hq hq' hc j hc' he

theorem clock_continuum :
    ∃ e : Edges, ValidEdges e ∧ RootedClock e .middle ∧
      ∀ z : ℝ, 5 / 2 < z → ∃ f : Edges, ValidEdges f ∧ RootedClock f .middle ∧
      observation f = observation e ∧ X (coordinates f) = z := by
  exact FilteredBinary.clock_continuum

theorem clock_at_most_two (a b c : Coordinates)
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c)
    (i j k : Placement) (hi : Clock a i) (hj : Clock b j) (hk : Clock c k)
    (hn : ¬FlatClock a) (he : coordinateObservation b = coordinateObservation a)
    (hf : coordinateObservation c = coordinateObservation a) :
    b = a ∨ c = a ∨ c = b := by
  exact FilteredBinary.clock_at_most_two a b c ha hb hc i j k hi hj hk hn he hf

theorem clock_two_placements :
    ∃ a b : Edges, ValidEdges a ∧ ValidEdges b ∧
      coordinates a = ⟨4/5, 3/5, 1/5, 1/5, 2/5⟩ ∧
      coordinates b = ⟨11/12, 7/9, 2/3, 79/108, 2/3⟩ ∧
      Clock (coordinates a) .left ∧ Clock (coordinates b) .middle ∧
      ¬FlatClock (coordinates a) ∧ a ≠ b ∧ observation b = observation a := by
  exact FilteredBinary.clock_two_placements

end FilteredBinaryChallenge
