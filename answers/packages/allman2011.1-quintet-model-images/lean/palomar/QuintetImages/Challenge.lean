import QuintetImages.Defs

noncomputable section
open QuintetImages
namespace QuintetImagesChallenge

theorem b_decode_encode (d : BData) : bDecode (bEncode d) = d := by
  sorry

theorem c_decode_encode (d : CData) : cDecode (cEncode d) = d := by
  sorry

theorem p_decode_encode (d : PData) : pDecode (pEncode d) = d := by
  sorry

theorem b_encode_mass (d : BData) : (∑ i, bEncode d i) = 1 := by
  sorry

theorem c_encode_mass (d : CData) : (∑ i, cEncode d i) = 1 := by
  sorry

theorem p_encode_mass (d : PData) : (∑ i, pEncode d i) = 1 := by
  sorry

theorem balanced_reconstruction (d : BData) (h : BClosed d)
    (hx : 0 < d.x) (hr : 0 < d.r) :
    PosUnit (bRoot d) ∧ PosUnit (d.r / bRoot d) ∧
      d = bParam d.x (bRoot d) (d.r / bRoot d) := by
  sorry

theorem balanced_coordinate_image (d : BData) :
    (∃ x y z : ℝ, ClosedUnit x ∧ ClosedUnit y ∧ ClosedUnit z ∧ d = bParam x y z) ↔ BClosed d := by
  sorry

theorem balanced_finite_coordinate_image (d : BData) :
    (∃ x y z : ℝ, PosUnit x ∧ PosUnit y ∧ PosUnit z ∧ d = bParam x y z) ↔ BFinite d := by
  sorry

theorem balanced_open_coordinate_image (d : BData) :
    (∃ x y z : ℝ, OpenUnit x ∧ OpenUnit y ∧ OpenUnit z ∧ d = bParam x y z) ↔ BOpen d := by
  sorry

theorem balanced_closed_image (u : Law) :
    BModel ClosedUnit u ↔ BHull u ∧ BClosed (bDecode u) := by
  sorry

theorem balanced_finite_image (u : Law) :
    BModel PosUnit u ↔ BHull u ∧ BFinite (bDecode u) := by
  sorry

theorem balanced_open_image (u : Law) :
    BModel OpenUnit u ↔ BHull u ∧ BOpen (bDecode u) := by
  sorry

theorem caterpillar_reconstruction (d : CData) (h : CClosed d)
    (hx : 0 < d.x) (hy : 0 < d.y) :
    ClosedUnit (d.p/d.n) ∧ d = cParam d.x d.y (d.p/d.n) := by
  sorry

theorem pseudo_reconstruction (d : PData) (h : PClosed d)
    (hx : 0 < d.x) (hy : 0 < d.y) :
    ClosedUnit (d.p/d.m) ∧ d = pParam d.x d.y (d.p/d.m) := by
  sorry

theorem caterpillar_coordinate_image (d : CData) :
    (∃ x y w : ℝ, ClosedUnit x ∧ ClosedUnit y ∧ ClosedUnit w ∧ d = cParam x y w) ↔ CClosed d := by
  sorry

theorem pseudo_coordinate_image (d : PData) :
    (∃ x y w : ℝ, ClosedUnit x ∧ ClosedUnit y ∧ ClosedUnit w ∧ d = pParam x y w) ↔ PClosed d := by
  sorry

theorem caterpillar_finite_coordinate_image (d : CData) :
    (∃ x y w : ℝ, PosUnit x ∧ PosUnit y ∧ PosUnit w ∧ d = cParam x y w) ↔ CFinite d := by
  sorry

theorem pseudo_finite_coordinate_image (d : PData) :
    (∃ x y w : ℝ, PosUnit x ∧ PosUnit y ∧ PosUnit w ∧ d = pParam x y w) ↔ PFinite d := by
  sorry

theorem caterpillar_open_coordinate_image (d : CData) :
    (∃ x y w : ℝ, OpenUnit x ∧ OpenUnit y ∧ OpenUnit w ∧ d = cParam x y w) ↔ COpen d := by
  sorry

theorem pseudo_open_coordinate_image (d : PData) :
    (∃ x y w : ℝ, OpenUnit x ∧ OpenUnit y ∧ OpenUnit w ∧ d = pParam x y w) ↔ POpen d := by
  sorry

theorem caterpillar_closed_image (u : Law) :
    CModel ClosedUnit u ↔ CHull u ∧ CClosed (cDecode u) := by
  sorry

theorem caterpillar_finite_image (u : Law) :
    CModel PosUnit u ↔ CHull u ∧ CFinite (cDecode u) := by
  sorry

theorem caterpillar_open_image (u : Law) :
    CModel OpenUnit u ↔ CHull u ∧ COpen (cDecode u) := by
  sorry

theorem pseudo_closed_image (u : Law) :
    PModel ClosedUnit u ↔ PHull u ∧ PClosed (pDecode u) := by
  sorry

theorem pseudo_finite_image (u : Law) :
    PModel PosUnit u ↔ PHull u ∧ PFinite (pDecode u) := by
  sorry

theorem pseudo_open_image (u : Law) :
    PModel OpenUnit u ↔ PHull u ∧ POpen (pDecode u) := by
  sorry

theorem balanced_fibre (x y z x' y' z' : ℝ) (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    balanced x y z = balanced x' y' z' ↔
      x = x' ∧ y*z = y'*z' ∧
        (x*(y*z) = 0 ∨ (y = y' ∧ z = z')) := by
  sorry

theorem caterpillar_fibre (x y w x' y' w' : ℝ) :
    caterpillar x y w = caterpillar x' y' w' ↔
      x = x' ∧ y = y' ∧ (x*y = 0 ∨ w = w') := by
  sorry

theorem pseudo_fibre (x y w x' y' w' : ℝ) :
    pseudocaterpillar x y w = pseudocaterpillar x' y' w' ↔
      x = x' ∧ y = y' ∧ (x*y = 0 ∨ w = w') := by
  sorry

theorem linear_constraints_insufficient :
    StrictLaw linearWitness ∧ BHull linearWitness ∧
      BalancedOrders linearWitness ∧ ¬ BModel ClosedUnit linearWitness := by
  sorry

theorem polynomial_equations_insufficient :
    StrictLaw algebraicWitness ∧ BHull algebraicWitness ∧
      BalancedOrders algebraicWitness ∧
      (bDecode algebraicWitness).m = (bDecode algebraicWitness).x*(bDecode algebraicWitness).r ∧
      ¬ BModel ClosedUnit algebraicWitness := by
  sorry

theorem algebraic_witness_extended_parameterization :
    algebraicWitness = balanced (1/2) (1/5) (5/2) := by
  sorry

end QuintetImagesChallenge
