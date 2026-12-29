module

public import RateThreshold.Defs
public import RateThreshold.HighDefs
public import RateThreshold.GateDefs
public import RateThreshold.ForkDefs
public import RateThreshold.EventDefs

@[expose] public section
namespace RateThresholdChallenge
open RateThreshold
open Filter Finset
open scoped Topology

theorem threshold_exact {ι : Type*} (W : ι → ℝ) (D c : ℝ) (active truth : ι → Prop) :
    passes W D c active truth ↔
      (∀ i, truth i → active i ∧ c*D ≤ W i) ∧
      (∀ i, active i → ¬ truth i → W i < c*D) := by
  sorry

theorem active_gap {ι : Type*} (W : ι → ℝ) (D c : ℝ) (active truth : ι → Prop)
    (i j : ι) (p : ¬ truth i) (q : truth j) (a : active i)
    (h : passes W D c active truth) :
    W i < W j := by
  sorry

theorem zero_column :
    witnessQ 0 1 2 3 = 0 ∧
    ∀ i, five (witnessFive i) = (![1/4,1/2,1/4,1/2,1/4,1/4] : Fin 6 → ℝ) i := by
  sorry

theorem zero_extension {A : (Fin 6 → ℝ) → ℝ} (h : Internal A) :
    witnessQ 0 1 2 3 = 0 ∧ 1/4 ≤ extendPair A witnessFive := by
  sorry

theorem row_derivative (p : ExpRow) (x : ℝ) :
    HasDerivAt (rowEval p) (rowEval (differential p) x) x := by
  sorry

theorem row_shift (p : ExpRow) (x a : ℝ) :
    rowEval (shift a p) x = rowEval p x / Real.exp (a*x) := by
  sorry

theorem finite_by_rolle (f g : ℝ → ℝ) (d : ∀ x, HasDerivAt f (g x) x)
    (z : {x | g x = 0}.Finite) :
    {x | f x = 0}.Finite := by
  sorry

theorem row_zeros (p : ExpRow) :
    (∀ x, rowEval p x = 0) ∨ {x | rowEval p x = 0}.Finite := by
  sorry

theorem row_add (p q : ExpRow) (x : ℝ) :
    rowEval (p ++ q) x = rowEval p x + rowEval q x := by
  sorry

theorem row_mul (p q : ExpRow) (x : ℝ) :
    rowEval (convolution p q) x = rowEval p x * rowEval q x := by
  sorry

theorem row_sign (p : ExpRow) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ x y, sameRegion s x y → (rowEval p x < 0 ↔ rowEval p y < 0) := by
  sorry

theorem piece_sign {f : ℝ → ℝ} (h : finitePieces f) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ x y, sameRegion s x y → (f x < 0 ↔ f y < 0) := by
  sorry

theorem gate_pieces {f : ℝ → ℝ} (h : ByGates f) : finitePieces f := by
  sorry

theorem finite_phases {ι : Type*} [Finite ι] (f : ι → ℝ → ℝ) (h : ∀ i, ByGates (f i)) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ x y, sameRegion s x y → ∀ i, (f i x < 0 ↔ f i y < 0) := by
  sorry

theorem filter_phases {ι : Type*} [Finite ι] (W A : ι → ℝ → ℝ) (D C : ℝ → ℝ)
    (hW : ∀ i, ByGates (W i)) (hA : ∀ i, ByGates (A i))
    (hD : ByGates D) (hC : ByGates C) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ x y, sameRegion s x y → ∀ i,
      (retained (W i x) (D x) (C x) (A i x < 0) ↔
       retained (W i y) (D y) (C y) (A i y < 0)) := by
  sorry

theorem mean_attained (R : Fin 4 → Fin 3 → ℝ) :
    (∃ f, columnMean R f = quartetMean R) ∧ (∀ f, quartetMean R ≤ columnMean R f) := by
  sorry

theorem sign_test (R : Fin 4 → Fin 3 → ℝ) (P U V : ℝ) :
    (U < quartetMean R / 3 ∧ V < quartetMean R / 3 ∧ quartetMean R / 3 ≤ P) ↔
    ((∀ f, 3*U < columnMean R f ∧ 3*V < columnMean R f) ∧
      ∃ f, columnMean R f ≤ 3*P) := by
  sorry

theorem quartet_unique (P U D : ℝ → ℝ) (c K : ℝ) (k : 0 < K)
    (p : Tendsto P atTop (𝓝 K)) (u : Tendsto U atTop (𝓝 K))
    (d : Tendsto D atTop (𝓝 (3*K))) (good : ∀ r : ℝ, 0 < r → U r < c*D r ∧ c*D r ≤ P r) :
    c = 1/3 := by
  sorry

theorem total_pairs (w : (Fin 4 → Bool) → ℝ) (p : ℝ)
    (h : ∀ i j : Fin 4, i < j →
      (∑ s, w s * (if s i ∧ s j then 1 else 0)) ≤ p^2) :
    (∑ s, w s * survivingPairs s) ≤ 6*p^2 := by
  sorry

theorem reset_bound (w f : (Fin 4 → Bool) → ℝ) (K p : ℝ)
    (hw : ∀ s, 0 ≤ w s) (one : ∑ s, w s = 1)
    (hk : K ∈ Set.Icc (0:ℝ) 1) (hf : ∀ s, f s ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i j : Fin 4, i < j →
      (∑ s, w s * (if s i ∧ s j then 1 else 0)) ≤ p^2)
    (fresh : ∀ s, survivingPairs s < 1 → f s = K) :
    Near K (6*p^2) (∑ s, w s * f s) := by
  sorry

theorem cutoff (ρ t : ℝ) (h : Real.log 1920 < 2*ρ*t) :
    15*(6*Real.exp (-(ρ*t))^2) < 3/64 := by
  sorry

theorem mean_internal {ι : Type*} [Fintype ι] [Nonempty ι] :
    Internal (fun x : ι → ℝ => (∑ i, x i) / Fintype.card ι) := by
  sorry

theorem selector_internal {ι : Type*} (A : (ι → ℝ) → ℝ) (h : ∀ x, ∃ i, A x = x i) :
    Internal A := by
  sorry

theorem internal_near {ι : Type*} {A : (ι → ℝ) → ℝ} (h : Internal A)
    (x : ι → ℝ) (a e : ℝ) (hx : ∀ i, Near a e (x i)) : Near a e (A x) := by
  sorry

theorem five_near (x : Fin 5 → ℝ) (K e : ℝ) (h : ∀ i, Near K e (x i)) :
    Near (K/2) (5*e/2) (five x) := by
  sorry

theorem pair_near {ι : Type*} {A : (ι → ℝ) → ℝ} (h : Internal A)
    (x : ι → Fin 5 → ℝ) (K e : ℝ) (hk : 0 ≤ K)
    (hx : ∀ i j, Near K e (x i j)) :
    Near (K/2) (5*e/2) (extendPair A x) := by
  sorry

theorem six_near {ι κ : Type*} {A : (ι → ℝ) → ℝ} {B : (κ → ℝ) → ℝ}
    (h : Internal A) (g : Internal B) (x y : ι → ℝ) (u v : κ → ℝ)
    (K e : ℝ) (hx : ∀ i, Near (K/2) (5*e/2) (x i)) (hy : ∀ i, Near (K/2) (5*e/2) (y i))
    (hu : ∀ i, Near (K/2) (5*e/2) (u i)) (hv : ∀ i, Near (K/2) (5*e/2) (v i)) :
    Near 0 (5*e) (extendSix A B x y u v) := by
  sorry

theorem separation_fails {ι : Type*} (W : ι → ℝ) (D c : ℝ) (active truth : ι → Prop)
    (p q : ι) (fp : ¬truth p) (alive : active p) (tq : truth q)
    (K e : ℝ) (small : 15*e < K)
    (a : Near (K/2) (5*e/2) (W p)) (b : Near 0 (5*e) (W q)) :
    ¬ passes W D c active truth := by
  sorry

theorem leaf_pos (t : Fork) : 1 ≤ leaves t := by
  sorry

theorem large_split (n : ℕ) (t : Fork) (hn : 7 ≤ n) (h : 3 ≤ leaves t) :
    hasLarge n t := by
  sorry

theorem high_failure {ι : Type*} (W : ι → ℝ) (D c : ℝ) (active truth : ι → Prop)
    (i j : ι) (a : active i) (p : ¬ truth i) (q : truth j)
    (ρ t : ℝ) (h : Real.log 1920 < 2*ρ*t)
    (hw : Near ((3/64)/2) (5*(6*Real.exp (-(ρ*t))^2)/2) (W i))
    (hj : Near 0 (5*(6*Real.exp (-(ρ*t))^2)) (W j)) :
    ¬ passes W D c active truth := by
  sorry

theorem sum_near {n : ℕ} (x : Fin n → ℝ) (a e : ℝ) (hx : ∀ i, Near a e (x i)) :
    Near (n*a) (n*e) (∑ i, x i) := by
  sorry

theorem residual_near {p m : ℕ} (K e t : ℝ) (w : Fin p → ℝ) (u : Fin m → ℝ)
    (ht : Near (4*K) e t) (hw : ∀ i, Near (K/2) (5*e/2) (w i))
    (hu : ∀ i, Near 0 (5*e) (u i)) :
    Near (saturatedMean (p+2) K) ((1+5*p/2+5*m)*e) (residual t w u) := by
  sorry

theorem only_fraction (n K c : ℝ) (pos : 0 < K)
    (equate : K/2 ≤ c * saturatedMean n K ∧ c * saturatedMean n K ≤ K/2) :
    c * (10-n) = 1 := by
  sorry

theorem large_obstruction (n K : ℝ) (pos : 0 < K) (hn : 10 ≤ n)
    (D W c : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hd : Near (saturatedMean n K) (K/8) D) (hw : Near (K/2) (K/8) W) :
    c * D < W := by
  sorry

theorem ten_percent (n K D W : ℝ) (hn : 5 ≤ n) (hk : 0 < K)
    (hd : Near (saturatedMean n K) (K/8) D) (hw : Near (K/2) (K/8) W) :
    D / 10 < W := by
  sorry

theorem kernel_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (a b : Base) :
    0 ≤ kernel x a b := by
  sorry

theorem kernel_row (x : ℝ) (a : Base) : ∑ b : Base, kernel x a b = 1 := by
  sorry

theorem joint_swap_left (x y : ℝ) (a b c d : Base) :
    joint x x x x y b a c d = joint x x x x y a b c d := by
  sorry

theorem joint_swap_right (x y : ℝ) (a b c d : Base) :
    joint x x x x y a b d c = joint x x x x y a b c d := by
  sorry

theorem kernel_symmetric (x : ℝ) (a b : Base) : kernel x a b = kernel x b a := by
  sorry

theorem joint_swap_sides (x y : ℝ) (a b c d : Base) :
    joint x x x x y c d a b = joint x x x x y a b c d := by
  sorry

theorem relabeled_joint_eq (i : Fin 4) (x y : ℝ) (a b c d : Base) :
    relabeledJoint i x y a b c d = joint x x x x y a b c d := by
  sorry

theorem marginal_missing_left (x y : ℝ) (a b : Base) :
    (∑ d : Base, joint x x x x y a d b b) =
      ∑ u : Base, ∑ v : Base,
        (1 / 4 : ℝ) * kernel x u a * kernel y u v * kernel x v b * kernel x v b := by
  sorry

theorem marginal_missing_right (x y : ℝ) (a b : Base) :
    (∑ d : Base, joint x x x x y a b b d) =
      ∑ u : Base, ∑ v : Base,
        (1 / 4 : ℝ) * kernel x u a * kernel x u b * kernel y u v * kernel x v b := by
  sorry

theorem raw_true_formula (x y : ℝ) : rawTrue x y = trueWeight x y := by
  sorry

theorem raw_false_formula (x y : ℝ) : rawFalse x y = falseWeight x y := by
  sorry

theorem raw_other_false_formula (x y : ℝ) : rawFalseOther x y = falseWeight x y := by
  sorry

theorem triplet_cross_formula (x y : ℝ) :
    tripletCross x y - rawFalse x y = pendantWeight x y := by
  sorry

theorem triplet_same_formula (x y : ℝ) :
    tripletSame x y - rawTrue x y =
      pendantWeight x y + 3*x^2*(1-x^2)*(1-y)/8 := by
  sorry

theorem raw_pendant_formula {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : y ≤ 1) :
    rawPendant x y = pendantWeight x y := by
  sorry

theorem actual_pendant_formula (i : Fin 4) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : y ≤ 1) :
    actualPendant i x y = pendantWeight x y := by
  sorry

theorem actual_mean_pendant_formula {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : y ≤ 1) :
    actualMeanPendant x y = pendantWeight x y := by
  sorry

theorem quartet_gap (x y : ℝ) :
    trueWeight x y - falseWeight x y = 3*x^2*(1+x^2)*(1-y)/8 := by
  sorry

theorem pendant_positive {x y : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : 0 ≤ y) :
    0 < pendantWeight x y := by
  sorry

theorem exact_threshold_interval {p f d θ : ℝ} (hd : 0 < d) :
    Correct p f d θ ↔ f/d < θ ∧ θ ≤ p/d := by
  sorry

theorem positive_quartic {z : ℝ} (hz : 0 < z) :
    0 < 4*z^4 + z^3 - 2*z + 1 := by
  sorry

theorem true_endpoint_gap {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    0 < trueWeight (z^3) z - pendantWeight (z^3) z / 3 := by
  sorry

theorem false_endpoint_gap {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    0 < pendantWeight (z^3) z / 3 - falseWeight (z^3) z := by
  sorry

theorem separation {z y : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hy : 0 ≤ y) (hy' : y ≤ z) :
    falseWeight (z^3) y < pendantWeight (z^3) y / 3 ∧
      pendantWeight (z^3) y / 3 < trueWeight (z^3) y := by
  sorry

theorem separation_correct {z y : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hy : 0 ≤ y) (hy' : y ≤ z) :
    Correct (trueWeight (z^3) y) (falseWeight (z^3) y)
      (pendantWeight (z^3) y) (1/3) := by
  sorry

theorem fidelity_pos (r t : ℝ) : 0 < fidelity r t := by
  sorry

theorem fidelity_lt_one {r t : ℝ} (hr : 0 < r) (ht : 0 < t) : fidelity r t < 1 := by
  sorry

theorem fidelity_cube (r t : ℝ) : (Real.exp (-(r*t)/3))^3 = fidelity r t := by
  sorry

theorem rate_sufficiency {t s : ℝ} (ht : 0 < t) (hs : t/3 ≤ s) :
    RateUniform t s (1/3) := by
  sorry

theorem fidelity_tendsto_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r : ℝ => fidelity r t) atTop (𝓝 0) := by
  sorry

theorem saturation_limits {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Tendsto (fun r : ℝ => trueWeight (fidelity r t) (fidelity r s)) atTop (𝓝 (3/64)) ∧
    Tendsto (fun r : ℝ => falseWeight (fidelity r t) (fidelity r s)) atTop (𝓝 (3/64)) ∧
    Tendsto (fun r : ℝ => pendantWeight (fidelity r t) (fidelity r s)) atTop (𝓝 (9/64)) := by
  sorry

theorem uniform_threshold_unique {t s θ : ℝ} (ht : 0 < t) (hs : 0 < s)
    (h : RateUniform t s θ) : θ = 1/3 := by
  sorry

theorem fidelity_derivative (t : ℝ) : HasDerivAt (fun r => fidelity r t) (-t) 0 := by
  sorry

theorem true_derivative (t s : ℝ) :
    HasDerivAt (fun r => trueWeight (fidelity r t) (fidelity r s)) (3*s/4) 0 := by
  sorry

theorem pendant_derivative (t s : ℝ) :
    HasDerivAt (fun r => pendantWeight (fidelity r t) (fidelity r s)) (3*t/4) 0 := by
  sorry

theorem uniform_geometry_necessary {t s θ : ℝ} (ht : 0 < t) (hs : 0 < s)
    (h : RateUniform t s θ) : t/3 ≤ s := by
  sorry

theorem rate_uniform_iff {t s θ : ℝ} (ht : 0 < t) (hs : 0 < s) :
    RateUniform t s θ ↔ θ = 1/3 ∧ t/3 ≤ s := by
  sorry

theorem no_other_percentage {t s c : ℝ} (ht : 0 < t) (hs : 0 < s) :
    RateUniform t s (c/100) ↔ c = 100/3 ∧ t/3 ≤ s := by
  sorry

theorem balanced_true_formula (x z y : ℝ) :
    (∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x z z y a a b b) =
      balancedTrue x z y := by
  sorry

theorem balanced_false_formulas (x z y : ℝ) :
    (∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x z z y a b a b) =
      balancedFalse x z y ∧
    (∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x z z y a b b a) =
      balancedFalse x z y := by
  sorry

theorem balanced_actual_pendant_formula (i : Fin 4) (x z y : ℝ) :
    balancedActualPendant i x z y =
      ![balancedPendant x z y, balancedPendant x z y,
        balancedPendant z x y, balancedPendant z x y] i := by
  sorry

theorem balanced_actual_mean_formula (x z y : ℝ) :
    balancedActualMean x z y = balancedMean x z y := by
  sorry

theorem balanced_cross_mean_formula (x z y : ℝ) :
    balancedCrossMean x z y =
      3*(3-x^2-z^2-x^2*z^2+4*x*z*y*(1-x*z))/64 := by
  sorry

theorem balanced_symmetries (x z y : ℝ) :
    balancedTrue x z y = balancedTrue z x y ∧
    balancedFalse x z y = balancedFalse z x y ∧
    balancedMean x z y = balancedMean z x y := by
  sorry

theorem balanced_mean_le_cross (x z y : ℝ) :
    balancedMean x z y ≤ balancedCrossMean x z y := by
  sorry

theorem balanced_ordered_pendant {x z y : ℝ}
    (hz : 0 ≤ z) (hzx : z ≤ x) (hx : x ≤ 1) (hy : y ≤ 1) :
    balancedPendant z x y = balancedCross z x y := by
  sorry

theorem balanced_switched_endpoint_gap {u v : ℝ}
    (hu : u < 1) (hv : 0 < v) (hvu : v ≤ u) :
    0 < (balancedSame (u^6) (v^6) (u*v) +
      balancedCross (v^6) (u^6) (u*v))/6 -
      balancedFalse (u^6) (v^6) (u*v) := by
  sorry

theorem balanced_cross_separation {u v y : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hy : 0 ≤ y) (hy' : y ≤ u*v) :
    balancedFalse (u^6) (v^6) y < balancedCrossMean (u^6) (v^6) y / 3 ∧
      balancedCrossMean (u^6) (v^6) y / 3 < balancedTrue (u^6) (v^6) y := by
  sorry

theorem balanced_switched_separation {u v y : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hvu : v ≤ u)
    (hy : 0 ≤ y) (hy' : y ≤ u*v) :
    balancedFalse (u^6) (v^6) y <
      (balancedSame (u^6) (v^6) y + balancedCross (v^6) (u^6) y)/6 := by
  sorry

theorem balanced_ordered_separation {u v y : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hvu : v ≤ u)
    (hy : 0 ≤ y) (hy' : y ≤ u*v) :
    balancedFalse (u^6) (v^6) y < balancedMean (u^6) (v^6) y / 3 ∧
      balancedMean (u^6) (v^6) y / 3 < balancedTrue (u^6) (v^6) y := by
  sorry

theorem balanced_separation {u v y : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hy : 0 ≤ y) (hy' : y ≤ u*v) :
    balancedFalse (u^6) (v^6) y < balancedMean (u^6) (v^6) y / 3 ∧
      balancedMean (u^6) (v^6) y / 3 < balancedTrue (u^6) (v^6) y := by
  sorry

theorem fidelity_sixth_power (r a : ℝ) :
    (Real.exp (-(r*a)/6))^6 = fidelity r a := by
  sorry

theorem balanced_rate_strict {a b s r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : (a+b)/6 ≤ s) :
    balancedFalse (fidelity r a) (fidelity r b) (fidelity r s) <
        balancedMean (fidelity r a) (fidelity r b) (fidelity r s)/3 ∧
      balancedMean (fidelity r a) (fidelity r b) (fidelity r s)/3 <
        balancedTrue (fidelity r a) (fidelity r b) (fidelity r s) := by
  sorry

theorem balanced_rate_sufficiency {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : (a+b)/6 ≤ s) :
    BalancedRateUniform a b s (1/3) := by
  sorry

theorem balanced_saturation_limits {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    Tendsto (fun r : ℝ => balancedTrue (fidelity r a) (fidelity r b) (fidelity r s))
      atTop (𝓝 (3/64)) ∧
    Tendsto (fun r : ℝ => balancedFalse (fidelity r a) (fidelity r b) (fidelity r s))
      atTop (𝓝 (3/64)) ∧
    Tendsto (fun r : ℝ => balancedMean (fidelity r a) (fidelity r b) (fidelity r s))
      atTop (𝓝 (9/64)) := by
  sorry

theorem balanced_threshold_unique {a b s θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (h : BalancedRateUniform a b s θ) : θ = 1/3 := by
  sorry

theorem balanced_true_derivative (a b s : ℝ) :
    HasDerivAt (fun r => balancedTrue (fidelity r a) (fidelity r b) (fidelity r s))
      (3*s/4) 0 := by
  sorry

theorem balanced_cross_derivative (a b s : ℝ) :
    HasDerivAt (fun r => balancedCross (fidelity r a) (fidelity r b) (fidelity r s))
      (3*a/4) 0 := by
  sorry

theorem balanced_same_derivative (a b s : ℝ) :
    HasDerivAt (fun r => balancedSame (fidelity r a) (fidelity r b) (fidelity r s))
      (3*a/4) 0 := by
  sorry

theorem common_min_right_slope {f g : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hg : HasDerivAt g d 0)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) :
    Tendsto (fun r : ℝ => r⁻¹ * min (f r) (g r)) (𝓝[>] 0) (𝓝 d) := by
  sorry

theorem balanced_mean_right_slope (a b s : ℝ) :
    Tendsto (fun r : ℝ => r⁻¹ * balancedMean
      (fidelity r a) (fidelity r b) (fidelity r s))
      (𝓝[>] 0) (𝓝 (3*(a+b)/8)) := by
  sorry

theorem balanced_geometry_necessary {a b s θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (h : BalancedRateUniform a b s θ) : (a+b)/6 ≤ s := by
  sorry

theorem balanced_rate_uniform_iff {a b s θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    BalancedRateUniform a b s θ ↔ θ = 1/3 ∧ (a+b)/6 ≤ s := by
  sorry

theorem balanced_percentage_iff {a b s c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    BalancedRateUniform a b s (c/100) ↔ c = 100/3 ∧ (a+b)/6 ≤ s := by
  sorry

theorem finite_mixture_separation {ι : Type*} (I : Finset ι) (w z y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hz : ∀ i ∈ I, 0 < z i ∧ z i < 1)
    (hy : ∀ i ∈ I, 0 ≤ y i ∧ y i ≤ z i)
    (hpos : ∃ i ∈ I, 0 < w i) :
    (∑ i ∈ I, w i * falseWeight ((z i)^3) (y i)) <
        (∑ i ∈ I, w i * pendantWeight ((z i)^3) (y i))/3 ∧
      (∑ i ∈ I, w i * pendantWeight ((z i)^3) (y i))/3 <
        ∑ i ∈ I, w i * trueWeight ((z i)^3) (y i) := by
  sorry

theorem finite_mixture_pendant {ι : Type*} (I : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i ∈ I, y i ≤ 1) :
    min (∑ i ∈ I, w i * (tripletSame (x i) (y i) - rawTrue (x i) (y i)))
      (∑ i ∈ I, w i * (tripletCross (x i) (y i) - rawFalse (x i) (y i))) =
      ∑ i ∈ I, w i * pendantWeight (x i) (y i) := by
  sorry

theorem balanced_mixture_bounds {ι : Type*} (I : Finset ι) (w x z y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∑ i ∈ I, w i * balancedMean (x i) (z i) (y i)) ≤
      balancedMixtureMean I w x z y ∧
    balancedMixtureMean I w x z y ≤
      ∑ i ∈ I, w i * balancedCrossMean (x i) (z i) (y i) := by
  sorry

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
  sorry

theorem robust_threshold {p f d phat fhat dhat ε δ : ℝ}
    (hp : |phat-p| ≤ ε) (hf : |fhat-f| ≤ ε) (hd : |dhat-d| ≤ 2*ε)
    (hgapF : δ ≤ d/3-f) (hgapP : δ ≤ p-d/3) (hε : 5*ε/3 < δ) :
    fhat < dhat/3 ∧ dhat/3 < phat := by
  sorry

theorem unequal_pendant_obstruction :
    let p := ∑ a : Base, ∑ b : Base, if a = b then 0 else
      joint (1/10) (9/10) (1/10) (9/10) (1/2) a a b b
    let f := ∑ a : Base, ∑ b : Base, if a = b then 0 else
      joint (1/10) (9/10) (1/10) (9/10) (1/2) a b a b
    p = 27501/640000 ∧ f = 54129/640000 ∧ ∀ d θ : ℝ, ¬Correct p f d θ := by
  sorry

theorem unequal_geometry_certificate :
    ((1/2 : ℝ)^12 < (1/10)*(9/10)*(1/10)*(9/10)) := by
  sorry

theorem unequal_length_certificate :
    (-Real.log (1/10) - Real.log (9/10) - Real.log (1/10) - Real.log (9/10))/12 <
      -Real.log (1/2) := by
  sorry

end RateThresholdChallenge
