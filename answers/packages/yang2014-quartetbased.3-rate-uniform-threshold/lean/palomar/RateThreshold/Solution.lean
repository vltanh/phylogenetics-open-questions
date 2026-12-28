module

public import RateThreshold.Main
public import RateThreshold.Obstructions
public import RateThreshold.Phases
public import RateThreshold.Event

@[expose] public section
namespace RateThresholdChallenge
open RateThreshold
open Filter Finset
open scoped Topology

theorem threshold_exact {ι : Type*} (W : ι → ℝ) (D c : ℝ) (active truth : ι → Prop) :
    passes W D c active truth ↔
      (∀ i, truth i → active i ∧ c*D ≤ W i) ∧
      (∀ i, active i → ¬ truth i → W i < c*D) := by
  exact RateThreshold.threshold_exact W D c active truth

theorem active_gap {ι : Type*} (W : ι → ℝ) (D c : ℝ) (active truth : ι → Prop)
    (i j : ι) (p : ¬ truth i) (q : truth j) (a : active i)
    (h : passes W D c active truth) :
    W i < W j := by
  exact RateThreshold.active_gap W D c active truth i j p q a h

theorem zero_column :
    witnessQ 0 1 2 3 = 0 ∧
    ∀ i, five (witnessFive i) = (![1/4,1/2,1/4,1/2,1/4,1/4] : Fin 6 → ℝ) i := by
  exact RateThreshold.zero_column

theorem zero_extension {A : (Fin 6 → ℝ) → ℝ} (h : Internal A) :
    witnessQ 0 1 2 3 = 0 ∧ 1/4 ≤ extendPair A witnessFive := by
  exact RateThreshold.zero_extension h

theorem row_derivative (p : ExpRow) (x : ℝ) :
    HasDerivAt (rowEval p) (rowEval (differential p) x) x := by
  exact RateThreshold.row_derivative p x

theorem row_shift (p : ExpRow) (x a : ℝ) :
    rowEval (shift a p) x = rowEval p x / Real.exp (a*x) := by
  exact RateThreshold.row_shift p x a

theorem finite_by_rolle (f g : ℝ → ℝ) (d : ∀ x, HasDerivAt f (g x) x)
    (z : {x | g x = 0}.Finite) :
    {x | f x = 0}.Finite := by
  exact RateThreshold.finite_by_rolle f g d z

theorem row_zeros (p : ExpRow) :
    (∀ x, rowEval p x = 0) ∨ {x | rowEval p x = 0}.Finite := by
  exact RateThreshold.row_zeros p

theorem row_add (p q : ExpRow) (x : ℝ) :
    rowEval (p ++ q) x = rowEval p x + rowEval q x := by
  exact RateThreshold.row_add p q x

theorem row_mul (p q : ExpRow) (x : ℝ) :
    rowEval (convolution p q) x = rowEval p x * rowEval q x := by
  exact RateThreshold.row_mul p q x

theorem row_sign (p : ExpRow) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ x y, sameRegion s x y → (rowEval p x < 0 ↔ rowEval p y < 0) := by
  exact RateThreshold.row_sign p

theorem piece_sign {f : ℝ → ℝ} (h : finitePieces f) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ x y, sameRegion s x y → (f x < 0 ↔ f y < 0) := by
  exact RateThreshold.piece_sign h

theorem gate_pieces {f : ℝ → ℝ} (h : ByGates f) : finitePieces f := by
  exact RateThreshold.gate_pieces h

theorem finite_phases {ι : Type*} [Finite ι] (f : ι → ℝ → ℝ) (h : ∀ i, ByGates (f i)) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ x y, sameRegion s x y → ∀ i, (f i x < 0 ↔ f i y < 0) := by
  exact RateThreshold.finite_phases f h

theorem filter_phases {ι : Type*} [Finite ι] (W A : ι → ℝ → ℝ) (D C : ℝ → ℝ)
    (hW : ∀ i, ByGates (W i)) (hA : ∀ i, ByGates (A i))
    (hD : ByGates D) (hC : ByGates C) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ x y, sameRegion s x y → ∀ i,
      (retained (W i x) (D x) (C x) (A i x < 0) ↔
       retained (W i y) (D y) (C y) (A i y < 0)) := by
  exact RateThreshold.filter_phases W A D C hW hA hD hC

theorem mean_attained (R : Fin 4 → Fin 3 → ℝ) :
    (∃ f, columnMean R f = quartetMean R) ∧ (∀ f, quartetMean R ≤ columnMean R f) := by
  exact RateThreshold.mean_attained R

theorem sign_test (R : Fin 4 → Fin 3 → ℝ) (P U V : ℝ) :
    (U < quartetMean R / 3 ∧ V < quartetMean R / 3 ∧ quartetMean R / 3 ≤ P) ↔
    ((∀ f, 3*U < columnMean R f ∧ 3*V < columnMean R f) ∧
      ∃ f, columnMean R f ≤ 3*P) := by
  exact RateThreshold.sign_test R P U V

theorem quartet_unique (P U D : ℝ → ℝ) (c K : ℝ) (k : 0 < K)
    (p : Tendsto P atTop (𝓝 K)) (u : Tendsto U atTop (𝓝 K))
    (d : Tendsto D atTop (𝓝 (3*K))) (good : ∀ r : ℝ, 0 < r → U r < c*D r ∧ c*D r ≤ P r) :
    c = 1/3 := by
  exact RateThreshold.quartet_unique P U D c K k p u d good

theorem total_pairs (w : (Fin 4 → Bool) → ℝ) (p : ℝ)
    (h : ∀ i j : Fin 4, i < j →
      (∑ s, w s * (if s i ∧ s j then 1 else 0)) ≤ p^2) :
    (∑ s, w s * survivingPairs s) ≤ 6*p^2 := by
  exact RateThreshold.total_pairs w p h

theorem reset_bound (w f : (Fin 4 → Bool) → ℝ) (K p : ℝ)
    (hw : ∀ s, 0 ≤ w s) (one : ∑ s, w s = 1)
    (hk : K ∈ Set.Icc (0:ℝ) 1) (hf : ∀ s, f s ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i j : Fin 4, i < j →
      (∑ s, w s * (if s i ∧ s j then 1 else 0)) ≤ p^2)
    (fresh : ∀ s, survivingPairs s < 1 → f s = K) :
    Near K (6*p^2) (∑ s, w s * f s) := by
  exact RateThreshold.reset_bound w f K p hw one hk hf h fresh

theorem cutoff (ρ t : ℝ) (h : Real.log 1920 < 2*ρ*t) :
    15*(6*Real.exp (-(ρ*t))^2) < 3/64 := by
  exact RateThreshold.cutoff ρ t h

theorem mean_internal {ι : Type*} [Fintype ι] [Nonempty ι] :
    Internal (fun x : ι → ℝ => (∑ i, x i) / Fintype.card ι) := by
  exact RateThreshold.mean_internal

theorem selector_internal {ι : Type*} (A : (ι → ℝ) → ℝ) (h : ∀ x, ∃ i, A x = x i) :
    Internal A := by
  exact RateThreshold.selector_internal A h

theorem internal_near {ι : Type*} {A : (ι → ℝ) → ℝ} (h : Internal A)
    (x : ι → ℝ) (a e : ℝ) (hx : ∀ i, Near a e (x i)) : Near a e (A x) := by
  exact RateThreshold.internal_near h x a e hx

theorem five_near (x : Fin 5 → ℝ) (K e : ℝ) (h : ∀ i, Near K e (x i)) :
    Near (K/2) (5*e/2) (five x) := by
  exact RateThreshold.five_near x K e h

theorem pair_near {ι : Type*} {A : (ι → ℝ) → ℝ} (h : Internal A)
    (x : ι → Fin 5 → ℝ) (K e : ℝ) (hk : 0 ≤ K)
    (hx : ∀ i j, Near K e (x i j)) :
    Near (K/2) (5*e/2) (extendPair A x) := by
  exact RateThreshold.pair_near h x K e hk hx

theorem six_near {ι κ : Type*} {A : (ι → ℝ) → ℝ} {B : (κ → ℝ) → ℝ}
    (h : Internal A) (g : Internal B) (x y : ι → ℝ) (u v : κ → ℝ)
    (K e : ℝ) (hx : ∀ i, Near (K/2) (5*e/2) (x i)) (hy : ∀ i, Near (K/2) (5*e/2) (y i))
    (hu : ∀ i, Near (K/2) (5*e/2) (u i)) (hv : ∀ i, Near (K/2) (5*e/2) (v i)) :
    Near 0 (5*e) (extendSix A B x y u v) := by
  exact RateThreshold.six_near h g x y u v K e hx hy hu hv

theorem separation_fails {ι : Type*} (W : ι → ℝ) (D c : ℝ) (active truth : ι → Prop)
    (p q : ι) (fp : ¬truth p) (alive : active p) (tq : truth q)
    (K e : ℝ) (small : 15*e < K)
    (a : Near (K/2) (5*e/2) (W p)) (b : Near 0 (5*e) (W q)) :
    ¬ passes W D c active truth := by
  exact RateThreshold.separation_fails W D c active truth p q fp alive tq K e small a b

theorem leaf_pos (t : Fork) : 1 ≤ leaves t := by
  exact RateThreshold.leaf_pos t

theorem large_split (n : ℕ) (t : Fork) (hn : 7 ≤ n) (h : 3 ≤ leaves t) :
    hasLarge n t := by
  exact RateThreshold.large_split n t hn h

theorem high_failure {ι : Type*} (W : ι → ℝ) (D c : ℝ) (active truth : ι → Prop)
    (i j : ι) (a : active i) (p : ¬ truth i) (q : truth j)
    (ρ t : ℝ) (h : Real.log 1920 < 2*ρ*t)
    (hw : Near ((3/64)/2) (5*(6*Real.exp (-(ρ*t))^2)/2) (W i))
    (hj : Near 0 (5*(6*Real.exp (-(ρ*t))^2)) (W j)) :
    ¬ passes W D c active truth := by
  exact RateThreshold.high_failure W D c active truth i j a p q ρ t h hw hj

theorem sum_near {n : ℕ} (x : Fin n → ℝ) (a e : ℝ) (hx : ∀ i, Near a e (x i)) :
    Near (n*a) (n*e) (∑ i, x i) := by
  exact RateThreshold.sum_near x a e hx

theorem residual_near {p m : ℕ} (K e t : ℝ) (w : Fin p → ℝ) (u : Fin m → ℝ)
    (ht : Near (4*K) e t) (hw : ∀ i, Near (K/2) (5*e/2) (w i))
    (hu : ∀ i, Near 0 (5*e) (u i)) :
    Near (saturatedMean (p+2) K) ((1+5*p/2+5*m)*e) (residual t w u) := by
  exact RateThreshold.residual_near K e t w u ht hw hu

theorem only_fraction (n K c : ℝ) (pos : 0 < K)
    (equate : K/2 ≤ c * saturatedMean n K ∧ c * saturatedMean n K ≤ K/2) :
    c * (10-n) = 1 := by
  exact RateThreshold.only_fraction n K c pos equate

theorem large_obstruction (n K : ℝ) (pos : 0 < K) (hn : 10 ≤ n)
    (D W c : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hd : Near (saturatedMean n K) (K/8) D) (hw : Near (K/2) (K/8) W) :
    c * D < W := by
  exact RateThreshold.large_obstruction n K pos hn D W c hc hd hw

theorem ten_percent (n K D W : ℝ) (hn : 5 ≤ n) (hk : 0 < K)
    (hd : Near (saturatedMean n K) (K/8) D) (hw : Near (K/2) (K/8) W) :
    D / 10 < W := by
  exact RateThreshold.ten_percent n K D W hn hk hd hw

theorem kernel_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (a b : Base) :
    0 ≤ kernel x a b := by
  exact RateThreshold.kernel_nonneg hx hx' a b

theorem kernel_row (x : ℝ) (a : Base) : ∑ b : Base, kernel x a b = 1 := by
  exact RateThreshold.kernel_row x a

theorem joint_swap_left (x y : ℝ) (a b c d : Base) :
    joint x x x x y b a c d = joint x x x x y a b c d := by
  exact RateThreshold.joint_swap_left x y a b c d

theorem joint_swap_right (x y : ℝ) (a b c d : Base) :
    joint x x x x y a b d c = joint x x x x y a b c d := by
  exact RateThreshold.joint_swap_right x y a b c d

theorem kernel_symmetric (x : ℝ) (a b : Base) : kernel x a b = kernel x b a := by
  exact RateThreshold.kernel_symmetric x a b

theorem joint_swap_sides (x y : ℝ) (a b c d : Base) :
    joint x x x x y c d a b = joint x x x x y a b c d := by
  exact RateThreshold.joint_swap_sides x y a b c d

theorem relabeled_joint_eq (i : Fin 4) (x y : ℝ) (a b c d : Base) :
    relabeledJoint i x y a b c d = joint x x x x y a b c d := by
  exact RateThreshold.relabeled_joint_eq i x y a b c d

theorem marginal_missing_left (x y : ℝ) (a b : Base) :
    (∑ d : Base, joint x x x x y a d b b) =
      ∑ u : Base, ∑ v : Base,
        (1 / 4 : ℝ) * kernel x u a * kernel y u v * kernel x v b * kernel x v b := by
  exact RateThreshold.marginal_missing_left x y a b

theorem marginal_missing_right (x y : ℝ) (a b : Base) :
    (∑ d : Base, joint x x x x y a b b d) =
      ∑ u : Base, ∑ v : Base,
        (1 / 4 : ℝ) * kernel x u a * kernel x u b * kernel y u v * kernel x v b := by
  exact RateThreshold.marginal_missing_right x y a b

theorem raw_true_formula (x y : ℝ) : rawTrue x y = trueWeight x y := by
  exact RateThreshold.raw_true_formula x y

theorem raw_false_formula (x y : ℝ) : rawFalse x y = falseWeight x y := by
  exact RateThreshold.raw_false_formula x y

theorem raw_other_false_formula (x y : ℝ) : rawFalseOther x y = falseWeight x y := by
  exact RateThreshold.raw_other_false_formula x y

theorem triplet_cross_formula (x y : ℝ) :
    tripletCross x y - rawFalse x y = pendantWeight x y := by
  exact RateThreshold.triplet_cross_formula x y

theorem triplet_same_formula (x y : ℝ) :
    tripletSame x y - rawTrue x y =
      pendantWeight x y + 3*x^2*(1-x^2)*(1-y)/8 := by
  exact RateThreshold.triplet_same_formula x y

theorem raw_pendant_formula {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : y ≤ 1) :
    rawPendant x y = pendantWeight x y := by
  exact RateThreshold.raw_pendant_formula hx hx' hy

theorem actual_pendant_formula (i : Fin 4) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : y ≤ 1) :
    actualPendant i x y = pendantWeight x y := by
  exact RateThreshold.actual_pendant_formula i hx hx' hy

theorem actual_mean_pendant_formula {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : y ≤ 1) :
    actualMeanPendant x y = pendantWeight x y := by
  exact RateThreshold.actual_mean_pendant_formula hx hx' hy

theorem quartet_gap (x y : ℝ) :
    trueWeight x y - falseWeight x y = 3*x^2*(1+x^2)*(1-y)/8 := by
  exact RateThreshold.quartet_gap x y

theorem pendant_positive {x y : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : 0 ≤ y) :
    0 < pendantWeight x y := by
  exact RateThreshold.pendant_positive hx hx' hy

theorem exact_threshold_interval {p f d θ : ℝ} (hd : 0 < d) :
    Correct p f d θ ↔ f/d < θ ∧ θ ≤ p/d := by
  exact RateThreshold.exact_threshold_interval hd

theorem positive_quartic {z : ℝ} (hz : 0 < z) :
    0 < 4*z^4 + z^3 - 2*z + 1 := by
  exact RateThreshold.positive_quartic hz

theorem true_endpoint_gap {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    0 < trueWeight (z^3) z - pendantWeight (z^3) z / 3 := by
  exact RateThreshold.true_endpoint_gap hz hz'

theorem false_endpoint_gap {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    0 < pendantWeight (z^3) z / 3 - falseWeight (z^3) z := by
  exact RateThreshold.false_endpoint_gap hz hz'

theorem separation {z y : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hy : 0 ≤ y) (hy' : y ≤ z) :
    falseWeight (z^3) y < pendantWeight (z^3) y / 3 ∧
      pendantWeight (z^3) y / 3 < trueWeight (z^3) y := by
  exact RateThreshold.separation hz hz' hy hy'

theorem separation_correct {z y : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hy : 0 ≤ y) (hy' : y ≤ z) :
    Correct (trueWeight (z^3) y) (falseWeight (z^3) y)
      (pendantWeight (z^3) y) (1/3) := by
  exact RateThreshold.separation_correct hz hz' hy hy'

theorem fidelity_pos (r t : ℝ) : 0 < fidelity r t := by
  exact RateThreshold.fidelity_pos r t

theorem fidelity_lt_one {r t : ℝ} (hr : 0 < r) (ht : 0 < t) : fidelity r t < 1 := by
  exact RateThreshold.fidelity_lt_one hr ht

theorem fidelity_cube (r t : ℝ) : (Real.exp (-(r*t)/3))^3 = fidelity r t := by
  exact RateThreshold.fidelity_cube r t

theorem rate_sufficiency {t s : ℝ} (ht : 0 < t) (hs : t/3 ≤ s) :
    RateUniform t s (1/3) := by
  exact RateThreshold.rate_sufficiency ht hs

theorem fidelity_tendsto_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r : ℝ => fidelity r t) atTop (𝓝 0) := by
  exact RateThreshold.fidelity_tendsto_zero ht

theorem saturation_limits {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Tendsto (fun r : ℝ => trueWeight (fidelity r t) (fidelity r s)) atTop (𝓝 (3/64)) ∧
    Tendsto (fun r : ℝ => falseWeight (fidelity r t) (fidelity r s)) atTop (𝓝 (3/64)) ∧
    Tendsto (fun r : ℝ => pendantWeight (fidelity r t) (fidelity r s)) atTop (𝓝 (9/64)) := by
  exact RateThreshold.saturation_limits ht hs

theorem uniform_threshold_unique {t s θ : ℝ} (ht : 0 < t) (hs : 0 < s)
    (h : RateUniform t s θ) : θ = 1/3 := by
  exact RateThreshold.uniform_threshold_unique ht hs h

theorem fidelity_derivative (t : ℝ) : HasDerivAt (fun r => fidelity r t) (-t) 0 := by
  exact RateThreshold.fidelity_derivative t

theorem true_derivative (t s : ℝ) :
    HasDerivAt (fun r => trueWeight (fidelity r t) (fidelity r s)) (3*s/4) 0 := by
  exact RateThreshold.true_derivative t s

theorem pendant_derivative (t s : ℝ) :
    HasDerivAt (fun r => pendantWeight (fidelity r t) (fidelity r s)) (3*t/4) 0 := by
  exact RateThreshold.pendant_derivative t s

theorem uniform_geometry_necessary {t s θ : ℝ} (ht : 0 < t) (hs : 0 < s)
    (h : RateUniform t s θ) : t/3 ≤ s := by
  exact RateThreshold.uniform_geometry_necessary ht hs h

theorem rate_uniform_iff {t s θ : ℝ} (ht : 0 < t) (hs : 0 < s) :
    RateUniform t s θ ↔ θ = 1/3 ∧ t/3 ≤ s := by
  exact RateThreshold.rate_uniform_iff ht hs

theorem no_other_percentage {t s c : ℝ} (ht : 0 < t) (hs : 0 < s) :
    RateUniform t s (c/100) ↔ c = 100/3 ∧ t/3 ≤ s := by
  exact RateThreshold.no_other_percentage ht hs

theorem balanced_true_formula (x z y : ℝ) :
    (∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x z z y a a b b) =
      balancedTrue x z y := by
  exact RateThreshold.balanced_true_formula x z y

theorem balanced_false_formulas (x z y : ℝ) :
    (∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x z z y a b a b) =
      balancedFalse x z y ∧
    (∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x z z y a b b a) =
      balancedFalse x z y := by
  exact RateThreshold.balanced_false_formulas x z y

theorem balanced_actual_pendant_formula (i : Fin 4) (x z y : ℝ) :
    balancedActualPendant i x z y =
      ![balancedPendant x z y, balancedPendant x z y,
        balancedPendant z x y, balancedPendant z x y] i := by
  exact RateThreshold.balanced_actual_pendant_formula i x z y

theorem balanced_actual_mean_formula (x z y : ℝ) :
    balancedActualMean x z y = balancedMean x z y := by
  exact RateThreshold.balanced_actual_mean_formula x z y

theorem balanced_cross_mean_formula (x z y : ℝ) :
    balancedCrossMean x z y =
      3*(3-x^2-z^2-x^2*z^2+4*x*z*y*(1-x*z))/64 := by
  exact RateThreshold.balanced_cross_mean_formula x z y

theorem balanced_symmetries (x z y : ℝ) :
    balancedTrue x z y = balancedTrue z x y ∧
    balancedFalse x z y = balancedFalse z x y ∧
    balancedMean x z y = balancedMean z x y := by
  exact RateThreshold.balanced_symmetries x z y

theorem balanced_mean_le_cross (x z y : ℝ) :
    balancedMean x z y ≤ balancedCrossMean x z y := by
  exact RateThreshold.balanced_mean_le_cross x z y

theorem balanced_ordered_pendant {x z y : ℝ}
    (hz : 0 ≤ z) (hzx : z ≤ x) (hx : x ≤ 1) (hy : y ≤ 1) :
    balancedPendant z x y = balancedCross z x y := by
  exact RateThreshold.balanced_ordered_pendant hz hzx hx hy

theorem balanced_switched_endpoint_gap {u v : ℝ}
    (hu : u < 1) (hv : 0 < v) (hvu : v ≤ u) :
    0 < (balancedSame (u^6) (v^6) (u*v) +
      balancedCross (v^6) (u^6) (u*v))/6 -
      balancedFalse (u^6) (v^6) (u*v) := by
  exact RateThreshold.balanced_switched_endpoint_gap hu hv hvu

theorem balanced_cross_separation {u v y : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hy : 0 ≤ y) (hy' : y ≤ u*v) :
    balancedFalse (u^6) (v^6) y < balancedCrossMean (u^6) (v^6) y / 3 ∧
      balancedCrossMean (u^6) (v^6) y / 3 < balancedTrue (u^6) (v^6) y := by
  exact RateThreshold.balanced_cross_separation hu hu' hv hv' hy hy'

theorem balanced_switched_separation {u v y : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hvu : v ≤ u)
    (hy : 0 ≤ y) (hy' : y ≤ u*v) :
    balancedFalse (u^6) (v^6) y <
      (balancedSame (u^6) (v^6) y + balancedCross (v^6) (u^6) y)/6 := by
  exact RateThreshold.balanced_switched_separation hu hu' hv hvu hy hy'

theorem balanced_ordered_separation {u v y : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hvu : v ≤ u)
    (hy : 0 ≤ y) (hy' : y ≤ u*v) :
    balancedFalse (u^6) (v^6) y < balancedMean (u^6) (v^6) y / 3 ∧
      balancedMean (u^6) (v^6) y / 3 < balancedTrue (u^6) (v^6) y := by
  exact RateThreshold.balanced_ordered_separation hu hu' hv hvu hy hy'

theorem balanced_separation {u v y : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hy : 0 ≤ y) (hy' : y ≤ u*v) :
    balancedFalse (u^6) (v^6) y < balancedMean (u^6) (v^6) y / 3 ∧
      balancedMean (u^6) (v^6) y / 3 < balancedTrue (u^6) (v^6) y := by
  exact RateThreshold.balanced_separation hu hu' hv hv' hy hy'

theorem fidelity_sixth_power (r a : ℝ) :
    (Real.exp (-(r*a)/6))^6 = fidelity r a := by
  exact RateThreshold.fidelity_sixth_power r a

theorem balanced_rate_strict {a b s r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : (a+b)/6 ≤ s) :
    balancedFalse (fidelity r a) (fidelity r b) (fidelity r s) <
        balancedMean (fidelity r a) (fidelity r b) (fidelity r s)/3 ∧
      balancedMean (fidelity r a) (fidelity r b) (fidelity r s)/3 <
        balancedTrue (fidelity r a) (fidelity r b) (fidelity r s) := by
  exact RateThreshold.balanced_rate_strict ha hb hr hs

theorem balanced_rate_sufficiency {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : (a+b)/6 ≤ s) :
    BalancedRateUniform a b s (1/3) := by
  exact RateThreshold.balanced_rate_sufficiency ha hb hs

theorem balanced_saturation_limits {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    Tendsto (fun r : ℝ => balancedTrue (fidelity r a) (fidelity r b) (fidelity r s))
      atTop (𝓝 (3/64)) ∧
    Tendsto (fun r : ℝ => balancedFalse (fidelity r a) (fidelity r b) (fidelity r s))
      atTop (𝓝 (3/64)) ∧
    Tendsto (fun r : ℝ => balancedMean (fidelity r a) (fidelity r b) (fidelity r s))
      atTop (𝓝 (9/64)) := by
  exact RateThreshold.balanced_saturation_limits ha hb hs

theorem balanced_threshold_unique {a b s θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (h : BalancedRateUniform a b s θ) : θ = 1/3 := by
  exact RateThreshold.balanced_threshold_unique ha hb hs h

theorem balanced_true_derivative (a b s : ℝ) :
    HasDerivAt (fun r => balancedTrue (fidelity r a) (fidelity r b) (fidelity r s))
      (3*s/4) 0 := by
  exact RateThreshold.balanced_true_derivative a b s

theorem balanced_cross_derivative (a b s : ℝ) :
    HasDerivAt (fun r => balancedCross (fidelity r a) (fidelity r b) (fidelity r s))
      (3*a/4) 0 := by
  exact RateThreshold.balanced_cross_derivative a b s

theorem balanced_same_derivative (a b s : ℝ) :
    HasDerivAt (fun r => balancedSame (fidelity r a) (fidelity r b) (fidelity r s))
      (3*a/4) 0 := by
  exact RateThreshold.balanced_same_derivative a b s

theorem common_min_right_slope {f g : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hg : HasDerivAt g d 0)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) :
    Tendsto (fun r : ℝ => r⁻¹ * min (f r) (g r)) (𝓝[>] 0) (𝓝 d) := by
  exact RateThreshold.common_min_right_slope hf hg hf₀ hg₀

theorem balanced_mean_right_slope (a b s : ℝ) :
    Tendsto (fun r : ℝ => r⁻¹ * balancedMean
      (fidelity r a) (fidelity r b) (fidelity r s))
      (𝓝[>] 0) (𝓝 (3*(a+b)/8)) := by
  exact RateThreshold.balanced_mean_right_slope a b s

theorem balanced_geometry_necessary {a b s θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (h : BalancedRateUniform a b s θ) : (a+b)/6 ≤ s := by
  exact RateThreshold.balanced_geometry_necessary ha hb hs h

theorem balanced_rate_uniform_iff {a b s θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    BalancedRateUniform a b s θ ↔ θ = 1/3 ∧ (a+b)/6 ≤ s := by
  exact RateThreshold.balanced_rate_uniform_iff ha hb hs

theorem balanced_percentage_iff {a b s c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    BalancedRateUniform a b s (c/100) ↔ c = 100/3 ∧ (a+b)/6 ≤ s := by
  exact RateThreshold.balanced_percentage_iff ha hb hs

theorem finite_mixture_separation {ι : Type*} (I : Finset ι) (w z y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hz : ∀ i ∈ I, 0 < z i ∧ z i < 1)
    (hy : ∀ i ∈ I, 0 ≤ y i ∧ y i ≤ z i)
    (hpos : ∃ i ∈ I, 0 < w i) :
    (∑ i ∈ I, w i * falseWeight ((z i)^3) (y i)) <
        (∑ i ∈ I, w i * pendantWeight ((z i)^3) (y i))/3 ∧
      (∑ i ∈ I, w i * pendantWeight ((z i)^3) (y i))/3 <
        ∑ i ∈ I, w i * trueWeight ((z i)^3) (y i) := by
  exact RateThreshold.finite_mixture_separation I w z y hw hz hy hpos

theorem finite_mixture_pendant {ι : Type*} (I : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i ∈ I, y i ≤ 1) :
    min (∑ i ∈ I, w i * (tripletSame (x i) (y i) - rawTrue (x i) (y i)))
      (∑ i ∈ I, w i * (tripletCross (x i) (y i) - rawFalse (x i) (y i))) =
      ∑ i ∈ I, w i * pendantWeight (x i) (y i) := by
  exact RateThreshold.finite_mixture_pendant I w x y hw hx hy

theorem balanced_mixture_bounds {ι : Type*} (I : Finset ι) (w x z y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∑ i ∈ I, w i * balancedMean (x i) (z i) (y i)) ≤
      balancedMixtureMean I w x z y ∧
    balancedMixtureMean I w x z y ≤
      ∑ i ∈ I, w i * balancedCrossMean (x i) (z i) (y i) := by
  exact RateThreshold.balanced_mixture_bounds I w x z y hw

theorem balanced_finite_mixture_separation {ι : Type*}
    (I : Finset ι) (w u v y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hu : ∀ i ∈ I, 0 < u i ∧ u i < 1)
    (hv : ∀ i ∈ I, 0 < v i ∧ v i < 1)
    (hy : ∀ i ∈ I, 0 ≤ y i ∧ y i ≤ u i * v i)
    (hpos : ∃ i ∈ I, 0 < w i) :
    (∑ i ∈ I, w i * balancedFalse ((u i)^6) ((v i)^6) (y i)) <
      balancedMixtureMean I w (fun i => (u i)^6) (fun i => (v i)^6) y / 3 ∧
    balancedMixtureMean I w (fun i => (u i)^6) (fun i => (v i)^6) y / 3 <
      ∑ i ∈ I, w i * balancedTrue ((u i)^6) ((v i)^6) (y i) := by
  exact RateThreshold.balanced_finite_mixture_separation I w u v y hw hu hv hy hpos

theorem robust_threshold {p f d phat fhat dhat ε δ : ℝ}
    (hp : |phat-p| ≤ ε) (hf : |fhat-f| ≤ ε) (hd : |dhat-d| ≤ 2*ε)
    (hgapF : δ ≤ d/3-f) (hgapP : δ ≤ p-d/3) (hε : 5*ε/3 < δ) :
    fhat < dhat/3 ∧ dhat/3 < phat := by
  exact RateThreshold.robust_threshold hp hf hd hgapF hgapP hε

theorem unequal_pendant_obstruction :
    let p := ∑ a : Base, ∑ b : Base, if a = b then 0 else
      joint (1/10) (9/10) (1/10) (9/10) (1/2) a a b b
    let f := ∑ a : Base, ∑ b : Base, if a = b then 0 else
      joint (1/10) (9/10) (1/10) (9/10) (1/2) a b a b
    p = 27501/640000 ∧ f = 54129/640000 ∧ ∀ d θ : ℝ, ¬Correct p f d θ := by
  exact RateThreshold.unequal_pendant_obstruction

theorem unequal_geometry_certificate :
    ((1/2 : ℝ)^12 < (1/10)*(9/10)*(1/10)*(9/10)) := by
  exact RateThreshold.unequal_geometry_certificate

theorem unequal_length_certificate :
    (-Real.log (1/10) - Real.log (9/10) - Real.log (1/10) - Real.log (9/10))/12 <
      -Real.log (1/2) := by
  exact RateThreshold.unequal_length_certificate

end RateThresholdChallenge
