module

public import QuartetCalibration.Defs
public import QuartetCalibration.SiteDefs
public import QuartetCalibration.RiskDefs
public import QuartetCalibration.AliasDefs
public import QuartetCalibration.CutDefs

@[expose] public section
namespace QuartetCalibrationChallenge
open QuartetCalibration
open scoped NNReal
open Finset Function Filter Topology

theorem displays_corner_iff {n : ℕ} (s t : Split n) :
    displays t (corner s) ↔ t = s := by
  sorry

theorem support_corner {n : ℕ} (s : Split n) : support (corner s) = {s} := by
  sorry

theorem profile_corner {n : ℕ} (w : Split n → ℝ≥0) (s : Split n) :
    profile w (corner s) = w s := by
  sorry

theorem profile_spike {n : ℕ} (s : Split n) (x : ℝ≥0) (q : Quartet n) :
    profile (spike s x) q = if displays s q then x else 0 := by
  sorry

theorem profile_add {n : ℕ} (u v : Split n → ℝ≥0) (q : Quartet n) :
    profile (fun s => u s + v s) q = profile u q + profile v q := by
  sorry

theorem profile_mul {n : ℕ} (c : ℝ≥0) (w : Split n → ℝ≥0) (q : Quartet n) :
    profile (fun s => c * w s) q = c * profile w q := by
  sorry

theorem profile_zero_of_inactive {n : ℕ} (q : Quartet n)
    (h : ¬∃ s : Split n, displays s q) (w : Split n → ℝ≥0) :
    profile w q = 0 := by
  sorry

theorem missing_resolution {n : ℕ} (s t u : Split n) (a b c d : Fin n)
    (p : separates s a b c d) (q : separates t a c b d) (v : separates u a d b c) :
    False := by
  sorry

theorem cut_identity {n : ℕ} (s : Split n) (a b c d : Fin n) (w : ℝ) :
    (w * cut s a c + w * cut s b d) - (w * cut s a b + w * cut s c d) =
      2 * ((if separates s a b c d then w else 0) -
        (if separates s a c b d then w else 0)) := by
  sorry

theorem path_identity {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0) (a b c d : Fin n) :
    let D := pathDist t w
    (D a c + D b d) - (D a b + D c d) =
      2 * (internalWeight w a b c d - internalWeight w a c b d) := by
  sorry

theorem zero_alternative {n : ℕ} (w : Split n → ℝ≥0) (a b c d : Fin n) :
    internalWeight w a b c d = 0 ∨ internalWeight w a c b d = 0 ∨
      internalWeight w a d b c = 0 := by
  sorry

theorem nonneg_internal {n : ℕ} (w : Split n → ℝ≥0) (a b c d : Fin n) :
    0 ≤ internalWeight w a b c d := by
  sorry

theorem recover_internal {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0) (a b c d : Fin n) :
    fromPairs (pathDist t w) a b c d = internalWeight w a b c d := by
  sorry

theorem recover_profile {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0) (q : Quartet n) :
    fromPairs (pathDist t w) (q.val 0) (q.val 1) (q.val 2) (q.val 3) = profile w q := by
  sorry

theorem extract_lipschitz {x y z u v w ε : ℝ} (hx : |u-x| ≤ 2*ε)
    (hy : |v-y| ≤ 2*ε) (hz : |w-z| ≤ 2*ε) :
    |extract u v w - extract x y z| ≤ 2*ε := by
  sorry

theorem uniform_quartet {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0)
    (D : Fin n → Fin n → ℝ) (ε : ℝ) (err : ∀ i j, i ≠ j → |D i j - pathDist t w i j| ≤ ε)
    (q : Quartet n) :
    |fromPairs D (q.val 0) (q.val 1) (q.val 2) (q.val 3) - (profile w q : ℝ)| ≤ 2*ε := by
  sorry

theorem split_minimum {n : ℕ} (w : Split n → ℝ≥0) (s : Split n) :
    IsLeast {x : ℝ≥0 | ∃ q, displays s q ∧ profile w q = x} (w s) := by
  sorry

theorem split_stability {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0) (s : Split n)
    (D : Fin n → Fin n → ℝ) (ε : ℝ) (err : ∀ i j, i ≠ j → |D i j - pathDist t w i j| ≤ ε)
    (r : ℝ) (least : IsLeast {x : ℝ | ∃ q : Quartet n, displays s q ∧
      fromPairs D (q.val 0) (q.val 1) (q.val 2) (q.val 3) = x} r) :
    |r - (w s : ℝ)| ≤ 2*ε := by
  sorry

theorem gap_row {n : ℕ} (w : Split n → ℝ≥0) (a b c d : Fin n)
    (left : d < a) (mid : a < c) (right : c < b) :
    internalWeight w a b c d = 0 := by
  sorry

theorem gap_upper {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0)
    (D : Fin n → Fin n → ℝ) (ε : ℝ) (err : ∀ i j, i ≠ j → |D i j - pathDist t w i j| ≤ ε)
    (a b c d : Fin n) (left : d < a) (mid : a < c) (right : c < b) :
    fromPairs D a b c d ≤ 2*ε := by
  sorry

theorem pooled_gap (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (ne : x ≠ y) :
    0 < extract (-Real.log ((x^2+y^2)/2))
      (-Real.log (((x+y)/2)^2)) (-Real.log (((x+y)/2)^2)) := by
  sorry

theorem persistent_gap (a b p : ℝ)
    (h : p * (a + |b|) ≤ a / 2) (pos : 0 ≤ p) :
    a / 2 ≤ (1-p)*a+p*b := by
  sorry

theorem posterior_bound (u v z L B d : ℝ) (zpos : 0 ≤ z) (Lpos : 0 ≤ L)
    (le : L ≤ B) (gap : v+d ≤ u) :
    L * (Real.exp v / (Real.exp u + Real.exp v + z)) ≤ B * Real.exp (-d) := by
  sorry

theorem lost_weight (a B : ℝ) (ha : 0 < a) (f : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ B * Real.exp (-((n:ℝ)*a))) :
    Tendsto f atTop (𝓝 0) := by
  sorry

theorem productMass_total {X : Type*} [Fintype X] (p : X → ℝ) (n : ℕ) :
    (∑ x : Fin n → X, productMass p x) = (∑ i, p i)^n := by
  sorry

theorem productLaw {X : Type*} [Fintype X] (p : X → ℝ) (hp : IsLaw p) (n : ℕ) :
    IsLaw (fun x : Fin n → X => productMass p x) := by
  sorry

theorem partial_product {X : Type*} [Fintype X] {m : ℕ} (p g : X → ℝ)
    (hp : IsLaw p) (A : Finset (Fin m)) :
    (∑ x : Fin m → X, productMass p x * ∏ i ∈ A, g (x i)) = (∑ x, p x * g x)^A.card := by
  sorry

theorem block_mean {X : Type*} [Fintype X] (p g : X → ℝ) (hp : IsLaw p)
    (n : ℕ) (hn : 0 < n) :
    (∑ x : Fin n → X, productMass p x * blockMean g x) = ∑ x, p x * g x := by
  sorry

theorem centered_second_moment {X : Type*} [Fintype X]
    (p f : X → ℝ) (hp : IsLaw p) (hf : (∑ x, p x * f x) = 0) (m : ℕ) :
    (∑ w : Fin m → X, productMass p w * (∑ j, f (w j)) ^ 2) =
      m * ∑ x, p x * f x ^ 2 := by
  sorry

theorem block_variance {X : Type*} [Fintype X] (p g : X → ℝ) (hp : IsLaw p)
    (n : ℕ) (hn : 0 < n) (μ : ℝ) (eq : (∑ x, p x * g x) = μ) :
    (∑ x : Fin n → X, productMass p x * (blockMean g x - μ)^2) =
      ((∑ x, p x * (g x)^2) - μ^2) / n := by
  sorry

theorem block_moment {X : Type*} [Fintype X] (p g : X → ℝ) (hp : IsLaw p)
    (n : ℕ) (hn : 0 < n) (μ q K : ℝ) (eq : (∑ x, p x * g x) = μ)
    (hg : ∀ x, g x ∈ Set.Icc 0 K) (upper : μ ≤ q) (size : K ≤ n * (1-q)) :
    (∑ x : Fin n → X, productMass p x * (blockMean g x)^2) ≤ q := by
  sorry

theorem sample_mean {X : Type*} [Fintype X] (p g : X → ℝ) (hp : IsLaw p)
    (m : ℕ) :
    (∑ x : Fin m → X, productMass p x * distanceSample g x) =
      truncated m (∑ x, p x * g x) := by
  sorry

theorem sample_bias (m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (le : z ≤ q) (hq : q < 1) :
    |truncated m z - (-Real.log (1-z))| ≤ tailBound m q := by
  sorry

theorem sample_second {X : Type*} [Fintype X] (p g : X → ℝ) (hp : IsLaw p)
    (m : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 < r) (cap : r < 1)
    (hSq : (∑ x, p x * g x ^ 2) ≤ r^2) :
    (∑ x : Fin m → X, productMass p x * distanceSample g x ^ 2) ≤
      (-Real.log (1-r))^2 := by
  sorry

theorem mixture_sum {C X : Type*} [Fintype C] [Fintype X] (w : C → ℝ)
    (p : C → X → ℝ) (f : X → ℝ) :
    (∑ x, mixture w p x * f x) = ∑ c, w c * ∑ x, p c x * f x := by
  sorry

theorem mixture_estimate {C X : Type*} [Fintype C] [Fintype X] (w : C → ℝ)
    (p : C → X → ℝ) (hw : IsLaw w) (hp : ∀ c, IsLaw (p c))
    (f : X → ℝ) (d : C → ℝ) (b V : ℝ)
    (bias : ∀ c, |(∑ x, p c x * f x) - d c| ≤ b)
    (second : ∀ c, (∑ x, p c x * (f x)^2) ≤ V) :
    IsLaw (mixture w p) ∧
    |(∑ x, mixture w p x * f x) - (∑ c, w c * d c)| ≤ b ∧
    (∑ x, mixture w p x * (f x)^2) ≤ V := by
  sorry

theorem locus_guarantee {C X : Type*} [Fintype C] [Fintype X]
    (w : C → ℝ) (p : C → X → ℝ) (hw : IsLaw w) (hp : ∀ c, IsLaw (p c))
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (g : X → ℝ)
    (z : C → ℝ) (r K : ℝ) (hr : 0 < r) (cap : r < 1)
    (hg : ∀ x, g x ∈ Set.Icc 0 K) (size : K ≤ n * (1-r^2))
    (hz : ∀ c, (∑ x, p c x * g x) = z c) (upper : ∀ c, z c ≤ r^2) :
    let F := fun x : Fin m → Fin n → X => distanceSample (blockMean g) x
    let ρ := mixture w (fun c (x : Fin m → Fin n → X) => productMass (productMass (p c)) x)
    IsLaw ρ ∧
    |(∑ x, ρ x * F x) - (∑ c, w c * (-Real.log (1-z c)))| ≤ tailBound m (r^2) ∧
    (∑ x, ρ x * (F x)^2) ≤ (-Real.log (1-r))^2 := by
  sorry

theorem group_error {X : Type*} [Fintype X] (p f : X → ℝ) (hp : IsLaw p)
    (n : ℕ) (hn : 0 < n) (V τ μ b : ℝ) (pos : 0 < τ)
    (size : 16*V ≤ n*τ^2) (second : (∑ x, p x * (f x)^2) ≤ V)
    (bias : |(∑ x, p x * f x) - μ| ≤ b) :
    tailMass (fun x : Fin n → X => productMass p x) (blockMean f) μ (b+τ) ≤ 1/16 := by
  sorry

theorem median_error {X : Type*} [Fintype X] (p f : X → ℝ) (hp : IsLaw p)
    (μ b : ℝ) (small : tailMass p f μ b ≤ 1/16) (l : ℕ) (med : (Fin l → X) → ℝ)
    (rank : ∀ x, isMedian (f ∘ x) (med x)) :
    tailMass (productMass p) med μ b ≤ (1/2)^l := by
  sorry

theorem signed_difference (n : ℕ) (f : ℝ → ℝ) :
    sideValue n (evenSide n) f - sideValue n (oddSide n) f = (fwdDiff (1 : ℝ))^[n] f 0 := by
  sorry

theorem moment_match (n : ℕ) (P : Polynomial ℝ) (hP : P.natDegree < n) :
    sideValue n (evenSide n) P.eval = sideValue n (oddSide n) P.eval := by
  sorry

theorem side_masses (m : ℕ) :
    (∑ k ∈ range (m+2), evenSide (m+1) k) = 2^m ∧
    (∑ k ∈ range (m+2), oddSide (m+1) k) = 2^m ∧
    ∀ k, 0 ≤ evenSide (m+1) k ∧ 0 ≤ oddSide (m+1) k := by
  sorry

theorem word_match (m l : ℕ) (hl : l ≤ m) (a b : Fin l → ℝ) :
    sideValue (m+1) (evenSide (m+1)) (fun x => ∏ i, (a i + b i*x)) =
      sideValue (m+1) (oddSide (m+1)) (fun x => ∏ i, (a i + b i*x)) := by
  sorry

theorem power_difference_nonneg (n j : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (fwdDiff (1 : ℝ))^[n] (fun r : ℝ => r ^ j) x := by
  sorry

theorem series_differences (n : ℕ) (h x : ℝ) (hh : 0 < h) (hx : 0 ≤ x)
    (cap : h * (x+n) < 1) :
    HasSum (fun j : ℕ => (fwdDiff (1 : ℝ))^[n] (fun r : ℝ => (h*r)^(j+1) / ((j:ℝ)+1)) x)
      ((fwdDiff (1 : ℝ))^[n] (logCurve h) x) := by
  sorry

theorem alias_gap (m : ℕ) (h : ℝ) (hh : 0 < h) (cap : h * (m+1) < 1) :
    h^(m+1) * m.factorial ≤
      sideValue (m+1) (evenSide (m+1)) (logCurve h) -
      sideValue (m+1) (oddSide (m+1)) (logCurve h) := by
  sorry

theorem unavoidable_error (m : ℕ) (h : ℝ) (hh : 0 < h) (cap : h * (m+1) < 1)
    (t : ℝ) :
    h^(m+1) * m.factorial / (2 * 2^m) ≤
      max |sideValue (m+1) (evenSide (m+1)) (logCurve h) / 2^m - t|
          |sideValue (m+1) (oddSide (m+1)) (logCurve h) / 2^m - t| := by
  sorry

theorem overlap_base {n : ℕ} (hn : 5 ≤ n) (s : Split n)
    (ha2 : s.val.1.val ≠ 2) :
    ∃ q : Quartet n, displays s q ∧ displays (baseSplit hn) q := by
  sorry

theorem overlap_to_base {n : ℕ} (hn : 5 ≤ n) (s : Split n) :
    (∃ q : Quartet n, displays s q ∧ displays (baseSplit hn) q) ∨
    ∃ (t : Split n) (q r : Quartet n),
      displays s q ∧ displays t q ∧ displays t r ∧ displays (baseSplit hn) r := by
  sorry

theorem base_ne_wrap {n : ℕ} (hn : 5 ≤ n) : baseSplit hn ≠ wrapSplit hn := by
  sorry

theorem shared_displays {n : ℕ} (hn : 5 ≤ n) :
    displays (baseSplit hn) (sharedQuartet hn) ∧
    displays (wrapSplit hn) (sharedQuartet hn) := by
  sorry

theorem preservation_identity {n : ℕ} (F : Quartet n → ℝ≥0 → ℝ≥0)
    (hF : Preserves F) (w : Split n → ℝ≥0) (q : Quartet n) :
    F q (profile w q) = profile (fun s => F (corner s) (w s)) q := by
  sorry

theorem calibration_on_split {n : ℕ} (F : Quartet n → ℝ≥0 → ℝ≥0)
    (h0 : ZeroFixing F) (hF : Preserves F) (s : Split n) (q : Quartet n)
    (hd : displays s q) (x : ℝ≥0) : F q x = F (corner s) x := by
  sorry

theorem common_corner {n : ℕ} (hn : 5 ≤ n) (F : Quartet n → ℝ≥0 → ℝ≥0)
    (h0 : ZeroFixing F) (hF : Preserves F) (s : Split n) (x : ℝ≥0) :
    F (corner s) x = F (corner (baseSplit hn)) x := by
  sorry

theorem common_active {n : ℕ} (hn : 5 ≤ n) (F : Quartet n → ℝ≥0 → ℝ≥0)
    (h0 : ZeroFixing F) (hF : Preserves F) (q : Quartet n)
    (hq : ∃ s : Split n, displays s q) (x : ℝ≥0) :
    F q x = F (corner (baseSplit hn)) x := by
  sorry

theorem common_additive {n : ℕ} (hn : 5 ≤ n) (F : Quartet n → ℝ≥0 → ℝ≥0)
    (h0 : ZeroFixing F) (hF : Preserves F) (x y : ℝ≥0) :
    F (corner (baseSplit hn)) (x + y) =
      F (corner (baseSplit hn)) x + F (corner (baseSplit hn)) y := by
  sorry

theorem nnreal_additive_linear (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0)
    (ha : ∀ x y, f (x + y) = f x + f y) :
    ∀ x, f x = f 1 * x := by
  sorry

theorem calibration_rigidity {n : ℕ} (hn : 5 ≤ n)
    (F : Quartet n → ℝ≥0 → ℝ≥0) (h0 : ZeroFixing F) :
    Preserves F ↔ ∃ c : ℝ≥0, ∀ q : Quartet n,
      (∃ s : Split n, displays s q) → ∀ x : ℝ≥0, F q x = c * x := by
  sorry

theorem diagonal_rigidity {n : ℕ} (hn : 5 ≤ n) (d : Quartet n → ℝ≥0) :
    Preserves (fun q x => d q * x) ↔ ∃ c : ℝ≥0, ∀ q : Quartet n,
      (∃ s : Split n, displays s q) → d q = c := by
  sorry

theorem four_support_sparse : ∀ q : Quartet 4, (support q).card ≤ 1 := by
  sorry

theorem uniform_preserves_four (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) :
    Preserves (n := 4) (fun _ => f) := by
  sorry

theorem square_fails {n : ℕ} (hn : 5 ≤ n) :
    ¬Preserves (n := n) (fun _ x => x ^ 2) := by
  sorry

theorem saturation_fails {n : ℕ} (hn : 5 ≤ n) :
    ¬Preserves (n := n) (fun _ x => x / (1 + x)) := by
  sorry

theorem weighted_loss_identifies {n : ℕ} (β : Quartet n → ℝ)
    (hβ : ∀ q, 0 ≤ β q) (hcorner : ∀ s : Split n, 0 < β (corner s))
    (u w : Split n → ℝ≥0) : loss β (profile u) w = 0 ↔ w = u := by
  sorry

theorem loss_nonneg {n : ℕ} (β : Quartet n → ℝ) (hβ : ∀ q, 0 ≤ β q)
    (y : Quartet n → ℝ≥0) (w : Split n → ℝ≥0) : 0 ≤ loss β y w := by
  sorry

theorem weighted_loss_minimizer {n : ℕ} (β : Quartet n → ℝ)
    (hβ : ∀ q, 0 ≤ β q) (hcorner : ∀ s : Split n, 0 < β (corner s))
    (u w : Split n → ℝ≥0) :
    (∀ v : Split n → ℝ≥0, loss β (profile u) w ≤ loss β (profile u) v) ↔ w = u := by
  sorry

end QuartetCalibrationChallenge
