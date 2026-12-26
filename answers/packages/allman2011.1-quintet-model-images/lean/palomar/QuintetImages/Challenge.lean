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

theorem prime_nodes {E : Type} [Fintype E] (p : E → ℕ)
    (hp : ∀ e, Nat.Prime (p e)) (hinj : Function.Injective p) :
    Function.Injective (node p) ∧ ∀ a, 0 < node p a := by
  sorry

theorem sample_open {E : Type} (p : E → ℕ) (hp : ∀ e, Nat.Prime (p e))
    (i : ℕ) (e : E) : OpenUnit (sample p i e) := by
  sorry

theorem sparse_zero {E : Type} [Fintype E] (p : E → ℕ)
    (hp : ∀ e, Nat.Prime (p e)) (hinj : Function.Injective p)
    (s : Finset (E → ℕ)) (b : (E → ℕ) → ℝ) :
    (∀ i : Fin s.card, ∑ a ∈ s, b a * powerTerm a (sample p i.val) = 0) ↔
      ∀ a ∈ s, b a = 0 := by
  sorry

theorem group_powers {E J H : Type} [Fintype E] [DecidableEq E] [Fintype J] [Fintype H]
    {d : ℕ} (a : H → E → ℕ) (b : J → Fin d → H → ℝ) (c : J → ℝ) :
    ∃ coef : (E → ℕ) → ℝ, ∀ x, pullback a b c x =
      ∑ u ∈ powerSums d a, coef u * powerTerm u x := by
  sorry

theorem invariant_test {E J H : Type} [Fintype E] [DecidableEq E] [Fintype J] [Fintype H]
    {d : ℕ} (a : H → E → ℕ) (b : J → Fin d → H → ℝ) (c : J → ℝ)
    (p : E → ℕ) (hp : ∀ e, Nat.Prime (p e)) (hinj : Function.Injective p)
    (D : ℝ → Prop) (hD : ∀ t, OpenUnit t → D t) :
    (∀ x, (∀ e, D (x e)) → pullback a b c x = 0) ↔
      ∀ i : Fin (powerSums d a).card, pullback a b c (sample p i.val) = 0 := by
  sorry

theorem sample_lower_bound {E : Type} [Fintype E] (s : Finset (E → ℕ)) {r : ℕ}
    (hr : r < s.card) (x : Fin r → E → ℝ) :
    ∃ b : s → ℝ, b ≠ 0 ∧ ∀ i, ∑ u : s, b u * powerTerm u.val (x i) = 0 := by
  sorry

theorem six_contrast (x y z t : ℝ) :
    contrast (caterpillar x y (z^6)) (caterpillar y z (t^6))
      (caterpillar (x*y) z (t^6)) = 0 := by
  sorry

theorem six_average (x y z t a b c d : ℝ) :
    contrast (average (caterpillar x y (z^6)) (caterpillar a b (c^6)))
      (average (caterpillar y z (t^6)) (caterpillar b c (d^6)))
      (average (caterpillar (x*y) z (t^6)) (caterpillar (a*b) c (d^6))) =
      (x-a)*(y-b)/4 := by
  sorry

theorem balanced_nontrivial (x y z : ℝ) (hy : ClosedUnit y) (hz : ClosedUnit z) :
    (∃ u v, ClosedUnit u ∧ ClosedUnit v ∧ (u, v) ≠ (y, z) ∧
      balanced x y z = balanced x u v) ↔ x*(y*z) = 0 ∧ y*z < 1 := by
  sorry

end QuintetImagesChallenge
