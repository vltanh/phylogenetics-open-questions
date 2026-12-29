module

public import QuartetCalibration.Main
public import QuartetCalibration.Minimum
public import QuartetCalibration.Risk
public import QuartetCalibration.Aliasing
public import QuartetCalibration.Comparison

@[expose] public section
namespace QuartetCalibrationChallenge
open QuartetCalibration
open scoped NNReal
open Finset Function Filter Topology

theorem displays_corner_iff {n : ℕ} (s t : Split n) :
    displays t (corner s) ↔ t = s := by
  exact QuartetCalibration.displays_corner_iff s t

theorem support_corner {n : ℕ} (s : Split n) : support (corner s) = {s} := by
  exact QuartetCalibration.support_corner s

theorem profile_corner {n : ℕ} (w : Split n → ℝ≥0) (s : Split n) :
    profile w (corner s) = w s := by
  exact QuartetCalibration.profile_corner w s

theorem profile_spike {n : ℕ} (s : Split n) (x : ℝ≥0) (q : Quartet n) :
    profile (spike s x) q = if displays s q then x else 0 := by
  exact QuartetCalibration.profile_spike s x q

theorem profile_add {n : ℕ} (u v : Split n → ℝ≥0) (q : Quartet n) :
    profile (fun s => u s + v s) q = profile u q + profile v q := by
  exact QuartetCalibration.profile_add u v q

theorem profile_mul {n : ℕ} (c : ℝ≥0) (w : Split n → ℝ≥0) (q : Quartet n) :
    profile (fun s => c * w s) q = c * profile w q := by
  exact QuartetCalibration.profile_mul c w q

theorem profile_zero_of_inactive {n : ℕ} (q : Quartet n)
    (h : ¬∃ s : Split n, displays s q) (w : Split n → ℝ≥0) :
    profile w q = 0 := by
  exact QuartetCalibration.profile_zero_of_inactive q h w

theorem missing_resolution {n : ℕ} (s t u : Split n) (a b c d : Fin n)
    (p : separates s a b c d) (q : separates t a c b d) (v : separates u a d b c) :
    False := by
  exact QuartetCalibration.missing_resolution s t u a b c d p q v

theorem cut_identity {n : ℕ} (s : Split n) (a b c d : Fin n) (w : ℝ) :
    (w * cut s a c + w * cut s b d) - (w * cut s a b + w * cut s c d) =
      2 * ((if separates s a b c d then w else 0) -
        (if separates s a c b d then w else 0)) := by
  exact QuartetCalibration.cut_identity s a b c d w

theorem path_identity {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0) (a b c d : Fin n) :
    let D := pathDist t w
    (D a c + D b d) - (D a b + D c d) =
      2 * (internalWeight w a b c d - internalWeight w a c b d) := by
  exact QuartetCalibration.path_identity t w a b c d

theorem zero_alternative {n : ℕ} (w : Split n → ℝ≥0) (a b c d : Fin n) :
    internalWeight w a b c d = 0 ∨ internalWeight w a c b d = 0 ∨
      internalWeight w a d b c = 0 := by
  exact QuartetCalibration.zero_alternative w a b c d

theorem nonneg_internal {n : ℕ} (w : Split n → ℝ≥0) (a b c d : Fin n) :
    0 ≤ internalWeight w a b c d := by
  exact QuartetCalibration.nonneg_internal w a b c d

theorem recover_internal {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0) (a b c d : Fin n) :
    fromPairs (pathDist t w) a b c d = internalWeight w a b c d := by
  exact QuartetCalibration.recover_internal t w a b c d

theorem recover_profile {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0) (q : Quartet n) :
    fromPairs (pathDist t w) (q.val 0) (q.val 1) (q.val 2) (q.val 3) = profile w q := by
  exact QuartetCalibration.recover_profile t w q

theorem extract_lipschitz {x y z u v w ε : ℝ} (hx : |u-x| ≤ 2*ε)
    (hy : |v-y| ≤ 2*ε) (hz : |w-z| ≤ 2*ε) :
    |extract u v w - extract x y z| ≤ 2*ε := by
  exact QuartetCalibration.extract_lipschitz hx hy hz

theorem uniform_quartet {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0)
    (D : Fin n → Fin n → ℝ) (ε : ℝ) (err : ∀ i j, i ≠ j → |D i j - pathDist t w i j| ≤ ε)
    (q : Quartet n) :
    |fromPairs D (q.val 0) (q.val 1) (q.val 2) (q.val 3) - (profile w q : ℝ)| ≤ 2*ε := by
  exact QuartetCalibration.uniform_quartet t w D ε err q

theorem split_minimum {n : ℕ} (w : Split n → ℝ≥0) (s : Split n) :
    IsLeast {x : ℝ≥0 | ∃ q, displays s q ∧ profile w q = x} (w s) := by
  exact QuartetCalibration.split_minimum w s

theorem split_stability {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0) (s : Split n)
    (D : Fin n → Fin n → ℝ) (ε : ℝ) (err : ∀ i j, i ≠ j → |D i j - pathDist t w i j| ≤ ε)
    (r : ℝ) (least : IsLeast {x : ℝ | ∃ q : Quartet n, displays s q ∧
      fromPairs D (q.val 0) (q.val 1) (q.val 2) (q.val 3) = x} r) :
    |r - (w s : ℝ)| ≤ 2*ε := by
  exact QuartetCalibration.split_stability t w s D ε err r least

theorem gap_row {n : ℕ} (w : Split n → ℝ≥0) (a b c d : Fin n)
    (left : d < a) (mid : a < c) (right : c < b) :
    internalWeight w a b c d = 0 := by
  exact QuartetCalibration.gap_row w a b c d left mid right

theorem gap_upper {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0)
    (D : Fin n → Fin n → ℝ) (ε : ℝ) (err : ∀ i j, i ≠ j → |D i j - pathDist t w i j| ≤ ε)
    (a b c d : Fin n) (left : d < a) (mid : a < c) (right : c < b) :
    fromPairs D a b c d ≤ 2*ε := by
  exact QuartetCalibration.gap_upper t w D ε err a b c d left mid right

theorem pooled_gap (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (ne : x ≠ y) :
    0 < extract (-Real.log ((x^2+y^2)/2))
      (-Real.log (((x+y)/2)^2)) (-Real.log (((x+y)/2)^2)) := by
  exact QuartetCalibration.pooled_gap x y hx hy ne

theorem persistent_gap (a b p : ℝ)
    (h : p * (a + |b|) ≤ a / 2) (pos : 0 ≤ p) :
    a / 2 ≤ (1-p)*a+p*b := by
  exact QuartetCalibration.persistent_gap a b p h pos

theorem posterior_bound (u v z L B d : ℝ) (zpos : 0 ≤ z) (Lpos : 0 ≤ L)
    (le : L ≤ B) (gap : v+d ≤ u) :
    L * (Real.exp v / (Real.exp u + Real.exp v + z)) ≤ B * Real.exp (-d) := by
  exact QuartetCalibration.posterior_bound u v z L B d zpos Lpos le gap

theorem lost_weight (a B : ℝ) (ha : 0 < a) (f : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ B * Real.exp (-((n:ℝ)*a))) :
    Tendsto f atTop (𝓝 0) := by
  exact QuartetCalibration.lost_weight a B ha f h

theorem productMass_total {X : Type*} [Fintype X] (p : X → ℝ) (n : ℕ) :
    (∑ x : Fin n → X, productMass p x) = (∑ i, p i)^n := by
  exact QuartetCalibration.productMass_total p n

theorem productLaw {X : Type*} [Fintype X] (p : X → ℝ) (hp : IsLaw p) (n : ℕ) :
    IsLaw (fun x : Fin n → X => productMass p x) := by
  exact QuartetCalibration.productLaw p hp n

theorem partial_product {X : Type*} [Fintype X] {m : ℕ} (p g : X → ℝ)
    (hp : IsLaw p) (A : Finset (Fin m)) :
    (∑ x : Fin m → X, productMass p x * ∏ i ∈ A, g (x i)) = (∑ x, p x * g x)^A.card := by
  exact QuartetCalibration.partial_product p g hp A

theorem block_mean {X : Type*} [Fintype X] (p g : X → ℝ) (hp : IsLaw p)
    (n : ℕ) (hn : 0 < n) :
    (∑ x : Fin n → X, productMass p x * blockMean g x) = ∑ x, p x * g x := by
  exact QuartetCalibration.block_mean p g hp n hn

theorem centered_second_moment {X : Type*} [Fintype X]
    (p f : X → ℝ) (hp : IsLaw p) (hf : (∑ x, p x * f x) = 0) (m : ℕ) :
    (∑ w : Fin m → X, productMass p w * (∑ j, f (w j)) ^ 2) =
      m * ∑ x, p x * f x ^ 2 := by
  exact QuartetCalibration.centered_second_moment p f hp hf m

theorem block_variance {X : Type*} [Fintype X] (p g : X → ℝ) (hp : IsLaw p)
    (n : ℕ) (hn : 0 < n) (μ : ℝ) (eq : (∑ x, p x * g x) = μ) :
    (∑ x : Fin n → X, productMass p x * (blockMean g x - μ)^2) =
      ((∑ x, p x * (g x)^2) - μ^2) / n := by
  exact QuartetCalibration.block_variance p g hp n hn μ eq

theorem block_moment {X : Type*} [Fintype X] (p g : X → ℝ) (hp : IsLaw p)
    (n : ℕ) (hn : 0 < n) (μ q K : ℝ) (eq : (∑ x, p x * g x) = μ)
    (hg : ∀ x, g x ∈ Set.Icc 0 K) (upper : μ ≤ q) (size : K ≤ n * (1-q)) :
    (∑ x : Fin n → X, productMass p x * (blockMean g x)^2) ≤ q := by
  exact QuartetCalibration.block_moment p g hp n hn μ q K eq hg upper size

theorem sample_mean {X : Type*} [Fintype X] (p g : X → ℝ) (hp : IsLaw p)
    (m : ℕ) :
    (∑ x : Fin m → X, productMass p x * distanceSample g x) =
      truncated m (∑ x, p x * g x) := by
  exact QuartetCalibration.sample_mean p g hp m

theorem sample_bias (m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (le : z ≤ q) (hq : q < 1) :
    |truncated m z - (-Real.log (1-z))| ≤ tailBound m q := by
  exact QuartetCalibration.sample_bias m z q hz le hq

theorem sample_second {X : Type*} [Fintype X] (p g : X → ℝ) (hp : IsLaw p)
    (m : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 < r) (cap : r < 1)
    (hSq : (∑ x, p x * g x ^ 2) ≤ r^2) :
    (∑ x : Fin m → X, productMass p x * distanceSample g x ^ 2) ≤
      (-Real.log (1-r))^2 := by
  exact QuartetCalibration.sample_second p g hp m hm r hr cap hSq

theorem mixture_sum {C X : Type*} [Fintype C] [Fintype X] (w : C → ℝ)
    (p : C → X → ℝ) (f : X → ℝ) :
    (∑ x, mixture w p x * f x) = ∑ c, w c * ∑ x, p c x * f x := by
  exact QuartetCalibration.mixture_sum w p f

theorem mixture_estimate {C X : Type*} [Fintype C] [Fintype X] (w : C → ℝ)
    (p : C → X → ℝ) (hw : IsLaw w) (hp : ∀ c, IsLaw (p c))
    (f : X → ℝ) (d : C → ℝ) (b V : ℝ)
    (bias : ∀ c, |(∑ x, p c x * f x) - d c| ≤ b)
    (second : ∀ c, (∑ x, p c x * (f x)^2) ≤ V) :
    IsLaw (mixture w p) ∧
    |(∑ x, mixture w p x * f x) - (∑ c, w c * d c)| ≤ b ∧
    (∑ x, mixture w p x * (f x)^2) ≤ V := by
  exact QuartetCalibration.mixture_estimate w p hw hp f d b V bias second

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
  exact QuartetCalibration.locus_guarantee w p hw hp n m hn hm g z r K hr cap hg size hz upper

theorem group_error {X : Type*} [Fintype X] (p f : X → ℝ) (hp : IsLaw p)
    (n : ℕ) (hn : 0 < n) (V τ μ b : ℝ) (pos : 0 < τ)
    (size : 16*V ≤ n*τ^2) (second : (∑ x, p x * (f x)^2) ≤ V)
    (bias : |(∑ x, p x * f x) - μ| ≤ b) :
    tailMass (fun x : Fin n → X => productMass p x) (blockMean f) μ (b+τ) ≤ 1/16 := by
  exact QuartetCalibration.group_error p f hp n hn V τ μ b pos size second bias

theorem median_error {X : Type*} [Fintype X] (p f : X → ℝ) (hp : IsLaw p)
    (μ b : ℝ) (small : tailMass p f μ b ≤ 1/16) (l : ℕ) (med : (Fin l → X) → ℝ)
    (rank : ∀ x, isMedian (f ∘ x) (med x)) :
    tailMass (productMass p) med μ b ≤ (1/2)^l := by
  exact QuartetCalibration.median_error p f hp μ b small l med rank

theorem signed_difference (n : ℕ) (f : ℝ → ℝ) :
    sideValue n (evenSide n) f - sideValue n (oddSide n) f = (fwdDiff (1 : ℝ))^[n] f 0 := by
  exact QuartetCalibration.signed_difference n f

theorem moment_match (n : ℕ) (P : Polynomial ℝ) (hP : P.natDegree < n) :
    sideValue n (evenSide n) P.eval = sideValue n (oddSide n) P.eval := by
  exact QuartetCalibration.moment_match n P hP

theorem side_masses (m : ℕ) :
    (∑ k ∈ range (m+2), evenSide (m+1) k) = 2^m ∧
    (∑ k ∈ range (m+2), oddSide (m+1) k) = 2^m ∧
    ∀ k, 0 ≤ evenSide (m+1) k ∧ 0 ≤ oddSide (m+1) k := by
  exact QuartetCalibration.side_masses m

theorem word_match (m l : ℕ) (hl : l ≤ m) (a b : Fin l → ℝ) :
    sideValue (m+1) (evenSide (m+1)) (fun x => ∏ i, (a i + b i*x)) =
      sideValue (m+1) (oddSide (m+1)) (fun x => ∏ i, (a i + b i*x)) := by
  exact QuartetCalibration.word_match m l hl a b

theorem power_difference_nonneg (n j : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (fwdDiff (1 : ℝ))^[n] (fun r : ℝ => r ^ j) x := by
  exact QuartetCalibration.power_difference_nonneg n j x hx

theorem series_differences (n : ℕ) (h x : ℝ) (hh : 0 < h) (hx : 0 ≤ x)
    (cap : h * (x+n) < 1) :
    HasSum (fun j : ℕ => (fwdDiff (1 : ℝ))^[n] (fun r : ℝ => (h*r)^(j+1) / ((j:ℝ)+1)) x)
      ((fwdDiff (1 : ℝ))^[n] (logCurve h) x) := by
  exact QuartetCalibration.series_differences n h x hh hx cap

theorem alias_gap (m : ℕ) (h : ℝ) (hh : 0 < h) (cap : h * (m+1) < 1) :
    h^(m+1) * m.factorial ≤
      sideValue (m+1) (evenSide (m+1)) (logCurve h) -
      sideValue (m+1) (oddSide (m+1)) (logCurve h) := by
  exact QuartetCalibration.alias_gap m h hh cap

theorem unavoidable_error (m : ℕ) (h : ℝ) (hh : 0 < h) (cap : h * (m+1) < 1)
    (t : ℝ) :
    h^(m+1) * m.factorial / (2 * 2^m) ≤
      max |sideValue (m+1) (evenSide (m+1)) (logCurve h) / 2^m - t|
          |sideValue (m+1) (oddSide (m+1)) (logCurve h) / 2^m - t| := by
  exact QuartetCalibration.unavoidable_error m h hh cap t

theorem overlap_base {n : ℕ} (hn : 5 ≤ n) (s : Split n)
    (ha2 : s.val.1.val ≠ 2) :
    ∃ q : Quartet n, displays s q ∧ displays (baseSplit hn) q := by
  exact QuartetCalibration.overlap_base hn s ha2

theorem overlap_to_base {n : ℕ} (hn : 5 ≤ n) (s : Split n) :
    (∃ q : Quartet n, displays s q ∧ displays (baseSplit hn) q) ∨
    ∃ (t : Split n) (q r : Quartet n),
      displays s q ∧ displays t q ∧ displays t r ∧ displays (baseSplit hn) r := by
  exact QuartetCalibration.overlap_to_base hn s

theorem base_ne_wrap {n : ℕ} (hn : 5 ≤ n) : baseSplit hn ≠ wrapSplit hn := by
  exact QuartetCalibration.base_ne_wrap hn

theorem shared_displays {n : ℕ} (hn : 5 ≤ n) :
    displays (baseSplit hn) (sharedQuartet hn) ∧
    displays (wrapSplit hn) (sharedQuartet hn) := by
  exact QuartetCalibration.shared_displays hn

theorem preservation_identity {n : ℕ} (F : Quartet n → ℝ≥0 → ℝ≥0)
    (hF : Preserves F) (w : Split n → ℝ≥0) (q : Quartet n) :
    F q (profile w q) = profile (fun s => F (corner s) (w s)) q := by
  exact QuartetCalibration.preservation_identity F hF w q

theorem calibration_on_split {n : ℕ} (F : Quartet n → ℝ≥0 → ℝ≥0)
    (h0 : ZeroFixing F) (hF : Preserves F) (s : Split n) (q : Quartet n)
    (hd : displays s q) (x : ℝ≥0) : F q x = F (corner s) x := by
  exact QuartetCalibration.calibration_on_split F h0 hF s q hd x

theorem common_corner {n : ℕ} (hn : 5 ≤ n) (F : Quartet n → ℝ≥0 → ℝ≥0)
    (h0 : ZeroFixing F) (hF : Preserves F) (s : Split n) (x : ℝ≥0) :
    F (corner s) x = F (corner (baseSplit hn)) x := by
  exact QuartetCalibration.common_corner hn F h0 hF s x

theorem common_active {n : ℕ} (hn : 5 ≤ n) (F : Quartet n → ℝ≥0 → ℝ≥0)
    (h0 : ZeroFixing F) (hF : Preserves F) (q : Quartet n)
    (hq : ∃ s : Split n, displays s q) (x : ℝ≥0) :
    F q x = F (corner (baseSplit hn)) x := by
  exact QuartetCalibration.common_active hn F h0 hF q hq x

theorem common_additive {n : ℕ} (hn : 5 ≤ n) (F : Quartet n → ℝ≥0 → ℝ≥0)
    (h0 : ZeroFixing F) (hF : Preserves F) (x y : ℝ≥0) :
    F (corner (baseSplit hn)) (x + y) =
      F (corner (baseSplit hn)) x + F (corner (baseSplit hn)) y := by
  exact QuartetCalibration.common_additive hn F h0 hF x y

theorem nnreal_additive_linear (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0)
    (ha : ∀ x y, f (x + y) = f x + f y) :
    ∀ x, f x = f 1 * x := by
  exact QuartetCalibration.nnreal_additive_linear f h0 ha

theorem calibration_rigidity {n : ℕ} (hn : 5 ≤ n)
    (F : Quartet n → ℝ≥0 → ℝ≥0) (h0 : ZeroFixing F) :
    Preserves F ↔ ∃ c : ℝ≥0, ∀ q : Quartet n,
      (∃ s : Split n, displays s q) → ∀ x : ℝ≥0, F q x = c * x := by
  exact QuartetCalibration.calibration_rigidity hn F h0

theorem diagonal_rigidity {n : ℕ} (hn : 5 ≤ n) (d : Quartet n → ℝ≥0) :
    Preserves (fun q x => d q * x) ↔ ∃ c : ℝ≥0, ∀ q : Quartet n,
      (∃ s : Split n, displays s q) → d q = c := by
  exact QuartetCalibration.diagonal_rigidity hn d

theorem four_support_sparse : ∀ q : Quartet 4, (support q).card ≤ 1 := by
  exact QuartetCalibration.four_support_sparse

theorem uniform_preserves_four (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) :
    Preserves (n := 4) (fun _ => f) := by
  exact QuartetCalibration.uniform_preserves_four f h0

theorem square_fails {n : ℕ} (hn : 5 ≤ n) :
    ¬Preserves (n := n) (fun _ x => x ^ 2) := by
  exact QuartetCalibration.square_fails hn

theorem saturation_fails {n : ℕ} (hn : 5 ≤ n) :
    ¬Preserves (n := n) (fun _ x => x / (1 + x)) := by
  exact QuartetCalibration.saturation_fails hn

theorem weighted_loss_identifies {n : ℕ} (β : Quartet n → ℝ)
    (hβ : ∀ q, 0 ≤ β q) (hcorner : ∀ s : Split n, 0 < β (corner s))
    (u w : Split n → ℝ≥0) : loss β (profile u) w = 0 ↔ w = u := by
  exact QuartetCalibration.weighted_loss_identifies β hβ hcorner u w

theorem loss_nonneg {n : ℕ} (β : Quartet n → ℝ) (hβ : ∀ q, 0 ≤ β q)
    (y : Quartet n → ℝ≥0) (w : Split n → ℝ≥0) : 0 ≤ loss β y w := by
  exact QuartetCalibration.loss_nonneg β hβ y w

theorem weighted_loss_minimizer {n : ℕ} (β : Quartet n → ℝ)
    (hβ : ∀ q, 0 ≤ β q) (hcorner : ∀ s : Split n, 0 < β (corner s))
    (u w : Split n → ℝ≥0) :
    (∀ v : Split n → ℝ≥0, loss β (profile u) w ≤ loss β (profile u) v) ↔ w = u := by
  exact QuartetCalibration.weighted_loss_minimizer β hβ hcorner u w

end QuartetCalibrationChallenge
