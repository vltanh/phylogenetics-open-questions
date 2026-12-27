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

theorem prime_nodes {E : Type} [Fintype E] (p : E → ℕ)
    (hp : ∀ e, Nat.Prime (p e)) (hinj : Function.Injective p) :
    Function.Injective (node p) ∧ ∀ a, 0 < node p a := by
  exact QuintetImages.prime_nodes p hp hinj

theorem sample_open {E : Type} (p : E → ℕ) (hp : ∀ e, Nat.Prime (p e))
    (i : ℕ) (e : E) : OpenUnit (sample p i e) := by
  exact QuintetImages.sample_open p hp i e

theorem sparse_zero {E : Type} [Fintype E] (p : E → ℕ)
    (hp : ∀ e, Nat.Prime (p e)) (hinj : Function.Injective p)
    (s : Finset (E → ℕ)) (b : (E → ℕ) → ℝ) :
    (∀ i : Fin s.card, ∑ a ∈ s, b a * powerTerm a (sample p i.val) = 0) ↔
      ∀ a ∈ s, b a = 0 := by
  exact QuintetImages.sparse_zero p hp hinj s b

theorem group_powers {E J H : Type} [Fintype E] [DecidableEq E] [Fintype J] [Fintype H]
    {d : ℕ} (a : H → E → ℕ) (b : J → Fin d → H → ℝ) (c : J → ℝ) :
    ∃ coef : (E → ℕ) → ℝ, ∀ x, pullback a b c x =
      ∑ u ∈ powerSums d a, coef u * powerTerm u x := by
  exact QuintetImages.group_powers a b c

theorem invariant_test {E J H : Type} [Fintype E] [DecidableEq E] [Fintype J] [Fintype H]
    {d : ℕ} (a : H → E → ℕ) (b : J → Fin d → H → ℝ) (c : J → ℝ)
    (p : E → ℕ) (hp : ∀ e, Nat.Prime (p e)) (hinj : Function.Injective p)
    (D : ℝ → Prop) (hD : ∀ t, OpenUnit t → D t) :
    (∀ x, (∀ e, D (x e)) → pullback a b c x = 0) ↔
      ∀ i : Fin (powerSums d a).card, pullback a b c (sample p i.val) = 0 := by
  exact QuintetImages.invariant_test a b c p hp hinj D hD

theorem sample_lower_bound {E : Type} [Fintype E] (s : Finset (E → ℕ)) {r : ℕ}
    (hr : r < s.card) (x : Fin r → E → ℝ) :
    ∃ b : s → ℝ, b ≠ 0 ∧ ∀ i, ∑ u : s, b u * powerTerm u.val (x i) = 0 := by
  exact QuintetImages.sample_lower_bound s hr x

theorem six_contrast (x y z t : ℝ) :
    contrast (caterpillar x y (z^6)) (caterpillar y z (t^6))
      (caterpillar (x*y) z (t^6)) = 0 := by
  exact QuintetImages.six_contrast x y z t

theorem six_average (x y z t a b c d : ℝ) :
    contrast (average (caterpillar x y (z^6)) (caterpillar a b (c^6)))
      (average (caterpillar y z (t^6)) (caterpillar b c (d^6)))
      (average (caterpillar (x*y) z (t^6)) (caterpillar (a*b) c (d^6))) =
      (x-a)*(y-b)/4 := by
  exact QuintetImages.six_average x y z t a b c d

theorem balanced_nontrivial (x y z : ℝ) (hy : ClosedUnit y) (hz : ClosedUnit z) :
    (∃ u v, ClosedUnit u ∧ ClosedUnit v ∧ (u, v) ≠ (y, z) ∧
      balanced x y z = balanced x u v) ↔ x*(y*z) = 0 ∧ y*z < 1 := by
  exact QuintetImages.balanced_nontrivial x y z hy hz

end QuintetImagesChallenge
