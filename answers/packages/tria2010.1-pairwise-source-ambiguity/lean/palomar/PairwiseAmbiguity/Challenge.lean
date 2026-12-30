module

public import PairwiseAmbiguity.QuartetDefs
public import PairwiseAmbiguity.CountDefs
public import PairwiseAmbiguity.BinaryDefs

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace PairwiseAmbiguityChallenge
open PairwiseAmbiguity Finset
open scoped Classical Topology

theorem channel_row {Q : Type} [Fintype Q] [DecidableEq Q] (s : ℝ) (x : Q) : ∑ y, channel s x y = 1 := by
  sorry

theorem channel_compose {Q : Type} [Fintype Q] [DecidableEq Q] (s t : ℝ) (x y : Q) :
    ∑ z, channel s x z * channel t z y = channel (s*t) x y := by
  sorry

theorem pair_mixture {Q : Type} [Fintype Q] [DecidableEq Q] (r u w : ℝ) (x y : Q) :
    pairLaw ((1-w)*r + w*u) x y = (1-w)*pairLaw r x y + w*pairLaw u x y := by
  sorry

theorem mismatch {Q : Type} [Fintype Q] [DecidableEq Q] (s : ℝ) (x : Q) :
    ∑ y, (if x = y then 0 else channel s x y) = (1 - 1 / (Fintype.card Q : ℝ)) * (1 - s) := by
  sorry

theorem fidelity_range (s : Split) (a : Fin 4 → ℝ) (b : ℝ) (h : Positive a b)
    (i : Fin 6) : 0 < fidelity s a b i ∧ fidelity s a b i < 1 := by
  sorry

theorem sharp_raw_gap (scale b : ℝ) (hscale : 0 < scale) (hb : 0 < b ∧ b < 1) :
    (∀ a, Positive a b → hammingGap scale a b ≤ scale*b) ∧
    (∀ eps > 0, ∃ a, Positive a b ∧ scale*b-eps < hammingGap scale a b) := by
  sorry

theorem slack_pos (r : PairVector) : 0 < slack r ↔
    (∀ i, 0 < r i) ∧ r 0*r 1 < r 3 ∧ r 0*r 3 < r 1 ∧
    r 5*r 1 < r 2 ∧ r 5*r 2 < r 1 ∧ r 1*r 4 < r 0*r 5 := by
  sorry

theorem quartet_pair_image (r : PairVector) :
    Image .ab_cd r ↔ 0 < slack r ∧ r 1*r 4 = r 2*r 3 := by
  sorry

theorem parameter_squares (a : Fin 4 → ℝ) (b : ℝ) (ha : Positive a b)
    (r : PairVector) (hr : fidelity .ab_cd a b = r) :
    a 0 ^ 2 = r 0*r 1/r 3 ∧ a 1 ^ 2 = r 0*r 3/r 1 ∧
    a 2 ^ 2 = r 5*r 1/r 2 ∧ a 3 ^ 2 = r 5*r 2/r 1 ∧ b ^ 2 = r 1*r 4/(r 0*r 5) := by
  sorry

theorem slack_bounds (r : PairVector) :
    (∀ i, slack r ≤ r i) ∧ slack r ≤ r 3 - r 0*r 1 ∧ slack r ≤ r 1 - r 0*r 3 ∧
    slack r ≤ r 2 - r 5*r 1 ∧ slack r ≤ r 1 - r 5*r 2 ∧ slack r ≤ r 0*r 5 - r 1*r 4 := by
  sorry

theorem small_weight (a : Fin 4 → ℝ) (b w : ℝ) (ha : Positive a b)
    (hw : w < slack (fidelity .ab_cd a b)/8) : w < b ∧ w < 1 := by
  sorry

theorem residual_positive (r u : PairVector) (w : ℝ)
    (hr : ∀ i, 0 < r i ∧ r i < 1) (hu : ∀ i, 0 < u i ∧ u i < 1)
    (hw : 0 < w) (hbound : w < slack r / 8) :
    0 < slack (residue r u w) := by
  sorry

theorem scale_formula (a : Fin 4 → ℝ) (b w : ℝ) (ha : Positive a b)
    (hw : 0 < w) (hw' : w < b) :
    0 < denominator a w (fidelity .ab_cd a b) ∧
    rootScale a w (fidelity .ab_cd a b) = 8*b / (56*b - 3*w) ∧
    0 < rootScale a w (fidelity .ab_cd a b) ∧ rootScale a w (fidelity .ab_cd a b) < 1 := by
  sorry

theorem competitor_positive (a : Fin 4 → ℝ) (b z : ℝ) (ha : Positive a b) (hz : 0 < z ∧ z < 1) :
    Positive (alternatives a z) (1/2) := by
  sorry

theorem solve_residue (a : Fin 4 → ℝ) (v : PairVector) (w : ℝ)
    (hw : w < 1) (hd : denominator a w v ≠ 0)
    (hs : 0 < slack (residue v (competitor a (rootScale a w v)) w)) :
    Image .ab_cd (residue v (competitor a (rootScale a w v)) w) ∧
    mix w (residue v (competitor a (rootScale a w v)) w) (competitor a (rootScale a w v)) = v := by
  sorry

theorem center_positive (a : Fin 4 → ℝ) (b w : ℝ)
    (ha : Positive a b) (hw : 0 < w) (hbound : w < slack (fidelity .ab_cd a b)/8) :
    let r := fidelity .ab_cd a b
    let z := rootScale a w r
    0 < denominator a w r ∧ (0 < z ∧ z < 1) ∧ 0 < slack (residue r (competitor a z) w) := by
  sorry

theorem fourth_gap (a : Fin 4 → ℝ) (b w z : ℝ) (ha : Positive a b)
    (hw : 0 < w ∧ w < 1) (hz : 0 < z ∧ z < 1)
    (A : Fin 4 → ℝ) (c : ℝ)
    (he : fidelity .ab_cd A c = residue (fidelity .ab_cd a b) (competitor a z) w) :
    fourth a * (1+w/2) < (1-w)*fourth A + w*fourth (alternatives a z) := by
  sorry

theorem quantitative_match (a : Fin 4 → ℝ) (b w : ℝ)
    (ha : Positive a b) (hw : 0 < w) (hbound : w < slack (fidelity .ab_cd a b)/8) :
    ∃ A B c d, Positive A c ∧ Positive B d ∧
      mix w (fidelity .ab_cd A c) (fidelity .ac_bd B d) = fidelity .ab_cd a b ∧
      fourth a * (1+w/2) < (1-w)*fourth A + w*fourth B := by
  sorry

theorem prescribed_alternative (a : Fin 4 → ℝ) (b w : ℝ)
    (ha : Positive a b) (hw : 0 < w) (hbound : w < slack (fidelity .ab_cd a b)/8) :
    ∃ A B c d, Positive A c ∧ Positive B d ∧
      mix w (fidelity .ab_cd A c) (fidelity .ac_bd B d) = fidelity .ab_cd a b ∧
      fourth a < (1-w)*fourth A + w*fourth B := by
  sorry

theorem open_alternative (a : Fin 4 → ℝ) (b w : ℝ)
    (ha : Positive a b) (hw : 0 < w) (hbound : w < slack (fidelity .ab_cd a b)/8) :
    ∀ᶠ v in 𝓝 (fidelity .ab_cd a b),
      ∃ A B, Image .ab_cd A ∧ Image .ac_bd B ∧ mix w A B = v := by
  sorry

theorem fixed_overlap (a : Fin 4 → ℝ) (b w : ℝ)
    (ha : Positive a b) (hw : 0 < w)
    (hbound : w < min (slack (fidelity .ab_cd a b)/8)
      (slack (fidelity .ab_cd (relabel a) b)/8)) :
    ∀ᶠ v in 𝓝 (fidelity .ab_cd a b),
      (∃ A B, Image .ab_cd A ∧ Image .ac_bd B ∧ mix w A B = v) ∧
      (∃ A C, Image .ab_cd A ∧ Image .ad_bc C ∧ mix w A C = v) := by
  sorry

theorem overlapping_alternatives (a : Fin 4 → ℝ) (b : ℝ) (ha : Positive a b) :
    ∃ w eps : ℝ, 0 < w ∧ w < 1 ∧ 0 < eps ∧
      ∀ r, ‖r-fidelity .ab_cd a b‖ < eps →
        (∃ A B, Image .ab_cd A ∧ Image .ac_bd B ∧ mix w A B = r) ∧
        (∃ A C, Image .ab_cd A ∧ Image .ad_bc C ∧ mix w A C = r) := by
  sorry

theorem metric_neighborhood (a : Fin 4 → ℝ) (b : ℝ) (ha : Positive a b) :
    ∀ᶠ v in 𝓝 (fidelity .ab_cd a b),
      (∀ i, 0 < v i ∧ v i < 1) ∧ positiveMetric (correction v) := by
  sorry

theorem nonadditive_ambiguity (a : Fin 4 → ℝ) (b : ℝ) (ha : Positive a b) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧ ∀ δ : ℝ, 0 < δ → ∃ u : PairVector, ∃ ε : ℝ, 0 < ε ∧
      ∀ v : PairVector, ‖v-u‖ < ε →
        ‖v-fidelity .ab_cd a b‖ < δ ∧ positiveMetric (correction v) ∧
        ThreeSumsDistinct (correction v) ∧
        (∃ A B, Image .ab_cd A ∧ Image .ac_bd B ∧ mix w A B = v) ∧
        (∃ A C, Image .ab_cd A ∧ Image .ad_bc C ∧ mix w A C = v) := by
  sorry

theorem graft_equality {X : Type} (arm : X → Fin 4) (path : X → ℝ)
    (within : X → X → ℝ) (R U V : Fin 4 → Fin 4 → ℝ) (w : ℝ)
    (h : ∀ i j, i ≠ j → (1-w)*R i j + w*U i j = V i j) :
    ∀ i j, (1-w)*graft arm path within R i j + w*graft arm path within U i j =
      graft arm path within V i j := by
  sorry

theorem cfn_law (s : Split) (a : Fin 4 → ℝ) (b : ℝ) (ha : Positive a b) :
    FullLaw (cfn s a b) := by
  sorry

theorem binary_formula (s : Split) (a : Fin 4 → ℝ) (b : ℝ) :
    cfn s a b = expansion (fidelity s a b) (fourth a) := by
  sorry

theorem parity_cancels (t : Pattern → ℝ) (k : Fin 4) (ht : omits t k) :
    ∑ x, t x * parity x = 0 := by
  sorry

theorem lower_marginals (r : PairVector) (h h' : ℝ) (t : Pattern → ℝ)
    (k : Fin 4) (ht : omits t k) :
    ∑ x, t x * expansion r h x = ∑ x, t x * expansion r h' x := by
  sorry

theorem pair_means (r : PairVector) (h h' : ℝ) (i j : Fin 4) :
    means (expansion r h) i j = means (expansion r h') i j := by
  sorry

theorem parity_gap (r : PairVector) (h h' : ℝ) :
    (∑ x, parity x * expansion r h x) - (∑ x, parity x * expansion r h' x) = h - h' := by
  sorry

theorem parity_mean (r : PairVector) (h : ℝ) : ∑ x, parity x * expansion r h x = h := by
  sorry

theorem histogram_mass {I : Type} [Fintype I] (p : I → ℝ) (m : ℕ) (h : I → ℕ) (hm : ∑ i, h i = m) :
    fiberMass p m h = (Nat.factorial m : ℝ) * ∏ i, (p i ^ h i / (Nat.factorial (h i) : ℝ)) := by
  sorry

theorem read_histogram {I J : Type} [Fintype I] (f : I → J → ℕ) {m : ℕ} (x : Fin m → I) :
    featureCount f (histogram x) = observable f x := by
  sorry

theorem central_mass {I : Type} [Fintype I] (p : I → ℝ) (hp : law p) (K : ℝ) (m : ℕ) (hm : 0 < m)
    (h : I → ℕ) (hc : central p K m h) :
    Real.exp (Real.log (2 * Real.pi) / 2 - ∑ i, (1 + K^2 / p i)) * Real.sqrt m ≤
      fiberMass p m h * (Real.sqrt m)^Fintype.card I := by
  sorry

theorem bounded_rounding {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℕ) (v : I → ℝ)
    (hv : ∀ j, ∑ i, v i * f i j = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∃ d : I → ℤ,
      (∀ j, ∑ i, d i * (f i j : ℤ) = 0) ∧ ∀ i, |(d i : ℝ) - m * v i| ≤ C := by
  sorry

theorem balanced_shift {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℕ) (p q : I → ℝ)
    (hp : law p) (hq : law q) (hmean : featureMean f p = featureMean f q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∃ d : I → ℤ, (∑ i, d i) = 0 ∧
      (∀ j, ∑ i, d i * (f i j : ℤ) = 0) ∧ ∀ i, |(d i : ℝ) - m * (q i - p i)| ≤ C := by
  sorry

theorem grid_size {I : Type} [Fintype I] (a : I) (m : ℕ) :
    (Real.sqrt m)^Fintype.card I ≤ (Fintype.card (Grid a m) : ℝ) * Real.sqrt m := by
  sorry

theorem matched_histograms {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℕ) (p q : I → ℝ)
    (hp : law p) (hq : law q) (hmean : featureMean f p = featureMean f q) (a : I) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ m ≥ N, ∃ H G : Grid a m → I → ℕ,
      Function.Injective H ∧ Function.Injective G ∧
      ∀ k, central p K m (H k) ∧ central q K m (G k) ∧
        featureCount f (H k) = featureCount f (G k) := by
  sorry

theorem common_mean_barrier {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℕ) (p q : I → ℝ)
    (hp : law p) (hq : law q) (hmean : featureMean f p = featureMean f q) (a : I) :
    ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, ∀ t : (J → ℕ) → ℝ,
      (∀ z, 0 ≤ t z ∧ t z ≤ 1) → η ≤ risk f p q m t := by
  sorry

theorem aggregate_lower {X Q : Type}
    [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q] (hq : 2 ≤ Fintype.card Q)
    (p q : Site X Q → ℝ) (hp : FullLaw p) (hlaw : FullLaw q)
    (hmean : ∀ i j, means p i j = means q i j) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ m : ℕ,
      ∀ test : (X → X → ℕ) → ℝ,
        (∀ z, 0 ≤ test z ∧ test z ≤ 1) → eta ≤ testingError (m := m) p q test := by
  sorry

theorem aggregate_error_bounded_away_from_zero {X Q : Type}
    [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q] (hq : 2 ≤ Fintype.card Q)
    (p q : Site X Q → ℝ) (hp : FullLaw p) (hlaw : FullLaw q)
    (hmean : ∀ i j, means p i j = means q i j) :
    ∃ eta : ℝ, 0 < eta ∧ ∃ N : ℕ, ∀ m ≥ N,
      ∀ test : (X → X → ℕ) → ℝ,
        (∀ z, 0 ≤ test z ∧ test z ≤ 1) → eta ≤ testingError (m := m) p q test := by
  sorry

theorem unequal_mean_test {I J : Type} [Fintype I] (f : I → J → ℕ) (p q : I → ℝ)
    (hp : law p) (hq : law q) (j : J) (h : featureMean f p j < featureMean f q j) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ m : ℕ, ∃ t : (J → ℕ) → ℝ,
      (∀ z, t z = 0 ∨ t z = 1) ∧ risk f p q m t ≤ 2 * ρ^m := by
  sorry

theorem binary_contrast (a : Fin 4 → ℝ) (b w : ℝ)
    (ha : Positive a b) (hw : 0 < w) (hbound : w < slack (fidelity .ab_cd a b)/8) :
    ∃ A B c d, Positive A c ∧ Positive B d ∧
      (let p := cfn .ab_cd a b
       let q := blend w (cfn .ab_cd A c) (cfn .ac_bd B d)
       FullLaw p ∧ FullLaw q ∧
       (∀ t k, omits t k → ∑ x, t x * p x = ∑ x, t x * q x) ∧
       (∑ x, parity x * p x) * (1+w/2) < ∑ x, parity x * q x ∧
       (∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, ∀ test : (Fin 4 → Fin 4 → ℕ) → ℝ,
         (∀ z, 0 ≤ test z ∧ test z ≤ 1) → η ≤ testingError (m := m) p q test) ∧
       ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ m : ℕ, ∃ t : (Unit → ℕ) → ℝ,
         (∀ z, t z = 0 ∨ t z = 1) ∧ risk allPlus p q m t ≤ 2 * ρ^m) := by
  sorry

end PairwiseAmbiguityChallenge
