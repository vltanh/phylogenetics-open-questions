import QuintetImages.Witnesses

noncomputable section
open QuintetImages
namespace QuintetImagesChallenge

theorem b_decode_encode (d : BData) : bDecode (bEncode d) = d := by
  exact QuintetImages.b_decode_encode d

theorem c_decode_encode (d : CData) : cDecode (cEncode d) = d := by
  exact QuintetImages.c_decode_encode d

theorem p_decode_encode (d : PData) : pDecode (pEncode d) = d := by
  exact QuintetImages.p_decode_encode d

theorem b_encode_mass (d : BData) : (∑ i, bEncode d i) = 1 := by
  exact QuintetImages.b_encode_mass d

theorem c_encode_mass (d : CData) : (∑ i, cEncode d i) = 1 := by
  exact QuintetImages.c_encode_mass d

theorem p_encode_mass (d : PData) : (∑ i, pEncode d i) = 1 := by
  exact QuintetImages.p_encode_mass d

theorem balanced_reconstruction (d : BData) (h : BClosed d)
    (hx : 0 < d.x) (hr : 0 < d.r) :
    PosUnit (bRoot d) ∧ PosUnit (d.r / bRoot d) ∧
      d = bParam d.x (bRoot d) (d.r / bRoot d) := by
  exact QuintetImages.balanced_reconstruction d h hx hr

theorem balanced_coordinate_image (d : BData) :
    (∃ x y z : ℝ, ClosedUnit x ∧ ClosedUnit y ∧ ClosedUnit z ∧ d = bParam x y z) ↔ BClosed d := by
  exact QuintetImages.balanced_coordinate_image d

theorem balanced_finite_coordinate_image (d : BData) :
    (∃ x y z : ℝ, PosUnit x ∧ PosUnit y ∧ PosUnit z ∧ d = bParam x y z) ↔ BFinite d := by
  exact QuintetImages.balanced_finite_coordinate_image d

theorem balanced_open_coordinate_image (d : BData) :
    (∃ x y z : ℝ, OpenUnit x ∧ OpenUnit y ∧ OpenUnit z ∧ d = bParam x y z) ↔ BOpen d := by
  exact QuintetImages.balanced_open_coordinate_image d

theorem balanced_closed_image (u : Law) :
    BModel ClosedUnit u ↔ BHull u ∧ BClosed (bDecode u) := by
  exact QuintetImages.balanced_closed_image u

theorem balanced_finite_image (u : Law) :
    BModel PosUnit u ↔ BHull u ∧ BFinite (bDecode u) := by
  exact QuintetImages.balanced_finite_image u

theorem balanced_open_image (u : Law) :
    BModel OpenUnit u ↔ BHull u ∧ BOpen (bDecode u) := by
  exact QuintetImages.balanced_open_image u

theorem caterpillar_reconstruction (d : CData) (h : CClosed d)
    (hx : 0 < d.x) (hy : 0 < d.y) :
    ClosedUnit (d.p/d.n) ∧ d = cParam d.x d.y (d.p/d.n) := by
  exact QuintetImages.caterpillar_reconstruction d h hx hy

theorem pseudo_reconstruction (d : PData) (h : PClosed d)
    (hx : 0 < d.x) (hy : 0 < d.y) :
    ClosedUnit (d.p/d.m) ∧ d = pParam d.x d.y (d.p/d.m) := by
  exact QuintetImages.pseudo_reconstruction d h hx hy

theorem caterpillar_coordinate_image (d : CData) :
    (∃ x y w : ℝ, ClosedUnit x ∧ ClosedUnit y ∧ ClosedUnit w ∧ d = cParam x y w) ↔ CClosed d := by
  exact QuintetImages.caterpillar_coordinate_image d

theorem pseudo_coordinate_image (d : PData) :
    (∃ x y w : ℝ, ClosedUnit x ∧ ClosedUnit y ∧ ClosedUnit w ∧ d = pParam x y w) ↔ PClosed d := by
  exact QuintetImages.pseudo_coordinate_image d

theorem caterpillar_finite_coordinate_image (d : CData) :
    (∃ x y w : ℝ, PosUnit x ∧ PosUnit y ∧ PosUnit w ∧ d = cParam x y w) ↔ CFinite d := by
  exact QuintetImages.caterpillar_finite_coordinate_image d

theorem pseudo_finite_coordinate_image (d : PData) :
    (∃ x y w : ℝ, PosUnit x ∧ PosUnit y ∧ PosUnit w ∧ d = pParam x y w) ↔ PFinite d := by
  exact QuintetImages.pseudo_finite_coordinate_image d

theorem caterpillar_open_coordinate_image (d : CData) :
    (∃ x y w : ℝ, OpenUnit x ∧ OpenUnit y ∧ OpenUnit w ∧ d = cParam x y w) ↔ COpen d := by
  exact QuintetImages.caterpillar_open_coordinate_image d

theorem pseudo_open_coordinate_image (d : PData) :
    (∃ x y w : ℝ, OpenUnit x ∧ OpenUnit y ∧ OpenUnit w ∧ d = pParam x y w) ↔ POpen d := by
  exact QuintetImages.pseudo_open_coordinate_image d

theorem caterpillar_closed_image (u : Law) :
    CModel ClosedUnit u ↔ CHull u ∧ CClosed (cDecode u) := by
  exact QuintetImages.caterpillar_closed_image u

theorem caterpillar_finite_image (u : Law) :
    CModel PosUnit u ↔ CHull u ∧ CFinite (cDecode u) := by
  exact QuintetImages.caterpillar_finite_image u

theorem caterpillar_open_image (u : Law) :
    CModel OpenUnit u ↔ CHull u ∧ COpen (cDecode u) := by
  exact QuintetImages.caterpillar_open_image u

theorem pseudo_closed_image (u : Law) :
    PModel ClosedUnit u ↔ PHull u ∧ PClosed (pDecode u) := by
  exact QuintetImages.pseudo_closed_image u

theorem pseudo_finite_image (u : Law) :
    PModel PosUnit u ↔ PHull u ∧ PFinite (pDecode u) := by
  exact QuintetImages.pseudo_finite_image u

theorem pseudo_open_image (u : Law) :
    PModel OpenUnit u ↔ PHull u ∧ POpen (pDecode u) := by
  exact QuintetImages.pseudo_open_image u

theorem balanced_fibre (x y z x' y' z' : ℝ) (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    balanced x y z = balanced x' y' z' ↔
      x = x' ∧ y*z = y'*z' ∧
        (x*(y*z) = 0 ∨ (y = y' ∧ z = z')) := by
  exact QuintetImages.balanced_fibre x y z x' y' z' hy hy'

theorem caterpillar_fibre (x y w x' y' w' : ℝ) :
    caterpillar x y w = caterpillar x' y' w' ↔
      x = x' ∧ y = y' ∧ (x*y = 0 ∨ w = w') := by
  exact QuintetImages.caterpillar_fibre x y w x' y' w'

theorem pseudo_fibre (x y w x' y' w' : ℝ) :
    pseudocaterpillar x y w = pseudocaterpillar x' y' w' ↔
      x = x' ∧ y = y' ∧ (x*y = 0 ∨ w = w') := by
  exact QuintetImages.pseudo_fibre x y w x' y' w'

theorem linear_constraints_insufficient :
    StrictLaw linearWitness ∧ BHull linearWitness ∧
      BalancedOrders linearWitness ∧ ¬ BModel ClosedUnit linearWitness := by
  exact QuintetImages.linear_constraints_insufficient

theorem polynomial_equations_insufficient :
    StrictLaw algebraicWitness ∧ BHull algebraicWitness ∧
      BalancedOrders algebraicWitness ∧
      (bDecode algebraicWitness).m = (bDecode algebraicWitness).x*(bDecode algebraicWitness).r ∧
      ¬ BModel ClosedUnit algebraicWitness := by
  exact QuintetImages.polynomial_equations_insufficient

theorem algebraic_witness_extended_parameterization :
    algebraicWitness = balanced (1/2) (1/5) (5/2) := by
  exact QuintetImages.algebraic_witness_extended_parameterization

end QuintetImagesChallenge
