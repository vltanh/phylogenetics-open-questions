module

public import ExactCycleTest.Statements

@[expose] public section

open scoped BigOperators
open ExactCycleTest

namespace ExactCycleTestChallenge

theorem three_cycle_image (i : Axis) (p : CF) :
    (∃ t : TriangleParameters, threeCycle i t = p) ↔
      ∃ x : ℝ, 1 / 6 < x ∧ x < 1 ∧ branch i x = p := by
  sorry

theorem four_cycle_inverse (p : CF) (hp : simplex p)
    (hpos : 0 < p 2) (h02 : p 2 < p 0) (h12 : p 2 < p 1) :
    let gamma := (1 + p 1 - p 0) / 2
    let u := 3 * p 2 / (1 + p 0 - p 1)
    let v := 3 * p 2 / (1 + p 1 - p 0)
    0 < gamma ∧ gamma < 1 ∧ 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧ fourCycle gamma u v = p := by
  sorry

theorem tail_polynomial (a s x : ℝ) (n : ℕ) (i : Axis) (hn : 0 < n)
    (ha : 0 ≤ a) (hlt : a < 1) (hx : a ≤ x) (hx1 : x ≤ 1) :
    trinomialTail a n (branch i x) s = bernstein n (tailControls a n s) x := by
  sorry

theorem finite_composite_size {X : Type*} [Fintype X]
    (p : Law X) (score u : X → ℝ) (alpha : ℝ) (ha : 0 ≤ alpha)
    (hu : ∀ x, tail p score (score x) ≤ u x) :
    weightedReject alpha u p ≤ alpha := by
  sorry

theorem sublevel_no_gap (f : ℕ → ℝ) (n u v w : ℕ) (s : ℝ)
    (hconvex : ∀ i j, i ≤ j → j < n → f (i + 1) - f i ≤ f (j + 1) - f j)
    (hu : u ≤ v) (hv : v ≤ w) (hw : w ≤ n)
    (hleft : f u < s) (hright : f w < s) : f v < s := by
  sorry

theorem restrict_polynomial (n : ℕ) (b : ℕ → ℝ) (l r t : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    bernstein n (restrict n b l r) t = bernstein n b (l + (r - l) * t) := by
  sorry

theorem restrict_adjacent (n k : ℕ) (b : ℕ → ℝ) (l r : ℝ)
    (hk : k < n) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hb : ∀ i, i ≤ n → 0 ≤ b i ∧ b i ≤ 1) :
    |restrict n b l r (k + 1) - restrict n b l r k| ≤ r - l := by
  sorry

theorem branch_clamp_minimum (a x : ℝ) (p : CF) (i : Axis)
    (hp : simplex p) (ha : 0 ≤ a) (hax : a ≤ x) (hx : x ≤ 1) :
    distanceToBranch a i p ≤ lossL1 p (branch i x) := by
  sorry

theorem branch_clamp_formula (a : ℝ) (p : CF) (i j k : Axis)
    (hp : simplex p) (ha : 0 ≤ a ∧ a ≤ 1)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let delta := max 0 (a - p i)
    distanceToBranch a i p = delta + max delta |p j - p k| := by
  sorry

theorem star_attained (i : Axis) :
    ∃ t : TriangleParameters, threeCycle i t = fun _ => 1/3 := by
  sorry

theorem obs_total {n : ℕ} {c : Cell} (hc : c ∈ grid n) : (∑ i, obs n c i) = n := by
  sorry

theorem obs_surjective (y : Counts) {n : ℕ} (h : (∑ i, y i) = n) :
    (⟨y 0, y 1⟩ : Cell) ∈ grid n ∧ obs n ⟨y 0, y 1⟩ = y := by
  sorry

theorem mass_expand (n : ℕ) (p : CF) :
    (∑ c ∈ grid n, mass n p c) = (∑ i, p i)^n := by
  sorry

theorem mass_total (n : ℕ) (p : CF) (hp : simplex p) :
    (∑ c ∈ grid n, mass n p c) = 1 := by
  sorry

theorem grid_card (n : ℕ) : (grid n).card = (n+2).choose 2 := by
  sorry

theorem empirical_simplex (n : ℕ) (y : Counts) (hn : 0 < n)
    (hy : (∑ i, y i) = n) : simplex (empirical n y) := by
  sorry

theorem empirical_pos (n : ℕ) (y : Counts) (hn : 0 < n) :
    0 < likelihood (empirical n y) y := by
  sorry

theorem saturated_max (n : ℕ) (y : Counts) (hn : 0 < n) (hy : (∑ i, y i) = n)
    (p : CF) (hp : ∀ i, 0 ≤ p i) (ht : (∑ i, p i) ≤ 1) :
    likelihood p y ≤ likelihood (empirical n y) y := by
  sorry

theorem branch_formula (n : ℕ) (y : Counts) (i : Axis) (x : ℝ)
    (hy : (∑ j, y j) = n) :
    likelihood (branch i x) y = x ^ y i * ((1-x)/2)^(n-y i) := by
  sorry

theorem dual_witness (a : ℝ) (n : ℕ) (y : Counts) (i : Axis) (ha : 0 ≤ a)
    (ha' : a < 1) (hn : 0 < n) (hy : (∑ j, y j) = n) :
    ∃ r : CF, (∀ j, 0 ≤ r j) ∧
      (∀ z, a ≤ z → z ≤ 1 → (∑ j, branch i z j * r j) ≤ 1) ∧
      branchMLE a n y i * likelihood r y = likelihood (empirical n y) y := by
  sorry

theorem branch_maximum (a : ℝ) (n : ℕ) (y : Counts) (i : Axis) (ha : 0 ≤ a)
    (ha' : a < 1) (hn : 0 < n) (hy : (∑ j, y j) = n) (z : ℝ) (hz : a ≤ z) (hz' : z ≤ 1) :
    likelihood (branch i z) y ≤ branchMLE a n y i := by
  sorry

theorem branch_positive (a : ℝ) (n : ℕ) (y : Counts) (i : Axis) (ha : 0 ≤ a)
    (ha' : a < 1) (hn : 0 < n) (hy : (∑ j, y j) = n) :
    0 < branchMLE a n y i := by
  sorry

theorem ratio_lrt (a : ℝ) (n : ℕ) (y : Counts)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hy : (∑ i, y i) = n) :
    (∃ p, cycleNull a p ∧ ratio a n y = likelihood p y / likelihood (empirical n y) y) ∧
      ∀ p, cycleNull a p → likelihood p y / likelihood (empirical n y) y ≤ ratio a n y := by
  sorry

theorem ratio_score_range (a : ℝ) (n : ℕ) (y : Counts)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hy : (∑ j, y j) = n) :
    0 < ratio a n y ∧ ratio a n y ≤ 1 := by
  sorry

theorem controls_range (a s : ℝ) (n m : ℕ) :
    0 ≤ tailControls a n s m ∧ tailControls a n s m ≤ 1 := by
  sorry

theorem pValue_attained (a : ℝ) (n : ℕ) (y : Counts) (ha : a ≤ 1) :
    ∃ x ∈ Set.Icc a 1, bernstein n (tailControls a n (ratio a n y)) x = pValue a n y ∧
      ∀ z ∈ Set.Icc a 1, bernstein n (tailControls a n (ratio a n y)) z ≤ pValue a n y := by
  sorry

theorem pValue_bounds (a : ℝ) (n : ℕ) (y : Counts) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    0 ≤ pValue a n y ∧ pValue a n y ≤ 1 := by
  sorry

theorem composite_size (a : ℝ) (n : ℕ) (p : CF) (u : Counts → ℝ) (α : ℝ)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hα : 0 ≤ α)
    (hp : cycleNull a p) (hu : ∀ y, (∑ i, y i) = n → pValue a n y ≤ u y) :
    rejectProb n p u α ≤ α := by
  sorry

theorem exact_size (a : ℝ) (n : ℕ) (p : CF) (α : ℝ)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hα : 0 ≤ α)
    (hp : cycleNull a p) :
    rejectProb n p (pValue a n) α ≤ α := by
  sorry

theorem sharp_threshold (a : ℝ) (n : ℕ) (y : Counts) (α : ℝ)
    (ha : a ≤ 1) (r : Counts → ℝ)
    (hr : ∀ c ∈ grid n, 0 ≤ r (obs n c))
    (he : ∀ c ∈ grid n, ratio a n (obs n c) ≤ ratio a n y → 1 ≤ r (obs n c))
    (h : ∀ p, cycleNull a p → randomized n p r ≤ α)
    (ha₀ : 0 ≤ a) : pValue a n y ≤ α := by
  sorry

theorem branch_duality (a : ℝ) (n : ℕ) (y : Counts) (i : Axis)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hy : (∑ j, y j) = n) :
    ∃ r : CF, (∀ j, 0 ≤ r j) ∧ branchRatio a n i y * likelihood r y = 1 ∧
      ∀ z : Counts, (∑ j, z j) = n → branchRatio a n i z * likelihood r z ≤ 1 := by
  sorry

theorem row_concavity (a : ℝ) (n m j : ℕ) (i : Axis)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hj : j+2 ≤ n-m) :
    branchRatio a n i (row n m j) * branchRatio a n i (row n m (j+2)) ≤
      branchRatio a n i (row n m (j+1)) ^ 2 := by
  sorry

theorem profile_slopes (a : ℝ) (n m : ℕ) (i : Axis)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hm : m ≤ n) :
    ∀ j k, j ≤ k → k < n-m →
      profile a n m i (j+1) - profile a n m i j ≤
      profile a n m i (k+1) - profile a n m i k := by
  sorry

theorem strict_row_interval (a s : ℝ) (n m u v w : ℕ) (i : Axis)
    (ha : 0 ≤ a) (ha' : a < 1) (hs : 0 < s) (hn : 0 < n) (hm : m ≤ n)
    (hu : u ≤ v) (hv : v ≤ w) (hw : w ≤ n-m)
    (hl : s < branchRatio a n i (row n m u)) (hr : s < branchRatio a n i (row n m w)) :
    s < branchRatio a n i (row n m v) := by
  sorry

theorem ratio_accept (a s : ℝ) (n : ℕ) (y : Counts) (hn : 0 < n) :
    s < ratio a n y ↔ ∃ i, s < branchRatio a n i y := by
  sorry

theorem restrict_left (n k : ℕ) (b : ℕ → ℝ) (l r : ℝ) (hk : k ≤ n) :
    restrict (n+1) b l r k = restrict n (controlsStep l b) l r k := by
  sorry

theorem restrict_right (n k : ℕ) (b : ℕ → ℝ) (l r : ℝ) :
    restrict (n+1) b l r (k+1) = restrict n (controlsStep r b) l r k := by
  sorry

theorem restrict_endpoints (n : ℕ) (b : ℕ → ℝ) (l r : ℝ) :
    restrict n b l r 0 = bernstein n b l ∧ restrict n b l r n = bernstein n b r := by
  sorry

theorem restrict_width (n k : ℕ) (b : ℕ → ℝ) (l r : ℝ)
    (hk : k ≤ n) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hb : ∀ i, i ≤ n → 0 ≤ b i ∧ b i ≤ 1) :
    restrict n b l r k ≤ bernstein n b l + n*(r-l) := by
  sorry

theorem interval_bound (n : ℕ) (b : ℕ → ℝ) (l r x M : ℝ)
    (hl : 0 ≤ l) (hlx : l ≤ x) (hxr : x ≤ r) (hr : r ≤ 1)
    (hM : ∀ k, k ≤ n → restrict n b l r k ≤ M) :
    bernstein n b x ≤ M := by
  sorry

theorem certified_upper (a : ℝ) (n : ℕ) (y : Counts) (u : ℝ) (ha : 0 ≤ a)
    (ha' : a ≤ 1)
    (h : ∀ x ∈ Set.Icc a 1, ∃ l r : ℝ, a ≤ l ∧ l ≤ x ∧ x ≤ r ∧ r ≤ 1 ∧
        ∀ k, k ≤ n → restrict n (tailControls a n (ratio a n y)) l r k ≤ u) :
    pValue a n y ≤ u := by
  sorry

theorem square_bound (a : ℝ) (n : ℕ) (y : Counts) (α : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (m : ℕ) (b : ℕ → ℝ) (g : ℝ → ℝ)
    (hid : ∀ x ∈ Set.Icc a 1,
      α - bernstein n (tailControls a n (ratio a n y)) x = g x ^ 2 * bernstein m b x)
    (cover : ∀ x ∈ Set.Icc a 1, ∃ l r : ℝ, a ≤ l ∧ l ≤ x ∧ x ≤ r ∧ r ≤ 1 ∧
        ∀ k, k ≤ m → 0 ≤ restrict m b l r k) :
    pValue a n y ≤ α := by
  sorry

theorem strict_cover (a : ℝ) (m : ℕ) (b : ℕ → ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : ∀ x ∈ Set.Icc a 1, 0 < bernstein m b x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l r : ℝ, a ≤ l → l ≤ r → r ≤ 1 → r-l ≤ δ →
      ∀ k, k ≤ m → 0 ≤ restrict m b l r k := by
  sorry

theorem distance_minimizer (a : ℝ) (p : CF) (hp : simplex p) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∃ q, cycleNull a q ∧ distance a p = lossL1 p q) ∧
      ∀ q, cycleNull a q → distance a p ≤ lossL1 p q := by
  sorry

theorem distance_lower (a : ℝ) (p q : CF) (hp : simplex p) (hq : simplex q)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    distance a p - lossL1 p q ≤ distance a q := by
  sorry

theorem binary_exp (u t : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t) :
    1-u + u*Real.exp t ≤ Real.exp (u*t + t^2/8) := by
  sorry

theorem loss_subset (p q : CF) (hp : simplex p) (hq : simplex q) :
    ∃ S : Finset Axis, lossL1 p q = 2 * (freq p S - freq q S) := by
  sorry

theorem tilt_total (p : CF) (S : Finset Axis) (t : ℝ) (hp : simplex p) (ht : 0 ≤ t) :
    (∑ i, tilt p S t i) ≤ 1 := by
  sorry

theorem tilt_likelihood (n : ℕ) (y : Counts) (hn : 0 < n) (hy : (∑ i, y i) = n)
    (p : CF) (S : Finset Axis) (t : ℝ) :
    likelihood (tilt p S t) y = likelihood p y *
      Real.exp (n * (t*(freq (empirical n y) S - freq p S) - t^2/8)) := by
  sorry

theorem pointwise_decay (n : ℕ) (y : Counts) (hn : 0 < n) (hy : (∑ i, y i) = n)
    (p : CF) (d : ℝ) (hp : simplex p) (hd : 0 ≤ d)
    (hs : d ≤ lossL1 (empirical n y) p) :
    likelihood p y / likelihood (empirical n y) y ≤ falloff n d := by
  sorry

theorem concentration (n : ℕ) (p : CF) (d : ℝ) (hn : 0 < n) (hp : simplex p) (hd : 0 < d) :
    lossTail n p d ≤ 6 * falloff n d := by
  sorry

theorem mass_bound (n : ℕ) (p : CF) (c : Cell) (hn : 0 < n) (hc : c ∈ grid n)
    (hp : simplex p) :
    mass n p c ≤ likelihood p (obs n c) / likelihood (empirical n (obs n c)) (obs n c) := by
  sorry

theorem pValue_ratio (a : ℝ) (n : ℕ) (y : Counts)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hy : (∑ j, y j) = n) :
    pValue a n y ≤ ((n+2).choose 2 : ℝ) * ratio a n y := by
  sorry

theorem pValue_distance (a : ℝ) (n : ℕ) (y : Counts) (d : ℝ)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hy : (∑ j, y j) = n)
    (hd : 0 ≤ d) (ht : d ≤ distance a (empirical n y)) :
    pValue a n y ≤ ((n+2).choose 2 : ℝ) * falloff n d := by
  sorry

theorem finite_power (a : ℝ) (n : ℕ) (p : CF) (α : ℝ)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hp : simplex p)
    (hd : 0 < distance a p)
    (hα : ((n+2).choose 2 : ℝ) * falloff n (distance a p / 2) ≤ α) :
    1 - 6 * falloff n (distance a p / 2) ≤ rejectProb n p (pValue a n) α := by
  sorry

theorem anomalous_overlap (x : ℝ) (hx : 1/6 < x) (hlt : x < 1/3) :
    (∃ t : TriangleParameters, threeCycle 2 t = branch 2 x) ∧ fourImage (branch 2 x) := by
  sorry

theorem tree_overlap (i : Axis) (x : ℝ) (hx : 1/3 < x) (hlt : x < 1) :
    (∃ t : TriangleParameters, threeCycle i t = branch i x) ∧
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ 1 - 2/3*u = x := by
  sorry

theorem four_dense_bound (F : CF → ℝ) (hF : Continuous F) (α : ℝ)
    (h : ∀ p, fourImage p → F p ≤ α)
    (p : CF) (hp : simplex p) : F p ≤ α := by
  sorry

theorem four_size_obstruction (n : ℕ) (w : Counts → ℝ) (α : ℝ)
    (h : ∀ p, fourImage p → randomized n p w ≤ α)
    (p : CF) (hp : simplex p) : randomized n p w ≤ α := by
  sorry

theorem screening_size {X J : Type*} [Fintype X] [Fintype J]
    (P : Law X) (n : J → ℕ) (p : J → CF) (Y : J → X → Counts)
    (α : J → ℝ) (screen : J → X → Bool) (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (hn : ∀ j, 0 < n j) (hp : ∀ j, cycleNull a (p j)) (hα : ∀ j, 0 ≤ α j)
    (hm : ∀ j (f : Counts → ℝ), (∑ x, f (Y j x)*P.mass x) = randomized (n j) (p j) f)
    (hs : ∀ j x, screen j x = true → pValue a (n j) (Y j x) ≤ α j) :
    (∑ x, if ∃ j, screen j x = true then P.mass x else 0) ≤ ∑ j, α j := by
  sorry

theorem balanced_ratio (a : ℝ) (n m u v : ℕ)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hm : m ≤ n)
    (hu : u ≤ n-m) (hv : min u (n-m-u) ≤ v) (hw : v ≤ max u (n-m-u)) :
    branchRatio a n 0 (row n m u) ≤ branchRatio a n 0 (row n m v) := by
  sorry

theorem tail_monotone (a : ℝ) (n : ℕ) (y z : Counts) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (le : ratio a n y ≤ ratio a n z) : pValue a n y ≤ pValue a n z := by
  sorry

theorem robust_screen {X J : Type*} [Fintype X] [Fintype J]
    (P : Law X) (n : J → ℕ) (p : J → CF) (Y Z : J → X → Counts)
    (α : J → ℝ) (screen : J → X → Bool) (a η : ℝ) (bad : X → Bool)
    (ha : 0 ≤ a) (ha' : a < 1)
    (hn : ∀ j, 0 < n j) (hp : ∀ j, cycleNull a (p j)) (hα : ∀ j, 0 ≤ α j)
    (hm : ∀ j (f : Counts → ℝ), (∑ x, f (Y j x)*P.mass x) = randomized (n j) (p j) f)
    (he : (∑ x, if bad x then P.mass x else 0) ≤ η)
    (hz : ∀ j x, bad x = false → ratio a (n j) (Y j x) ≤ ratio a (n j) (Z j x))
    (hs : ∀ j x, screen j x = true → pValue a (n j) (Z j x) ≤ α j) :
    (∑ x, if ∃ j, screen j x = true then P.mass x else 0) ≤ η + ∑ j, α j := by
  sorry

theorem robust_power {X : Type*} [Fintype X]
    (P : Law X) (n : ℕ) (p : CF) (Y Z : X → Counts)
    (a α t u ε η : ℝ) (bad : X → Bool)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hp : simplex p)
    (hm : ∀ f : Counts → ℝ, (∑ x, f (Y x)*P.mass x) = randomized n p f)
    (he : (∑ x, if bad x then P.mass x else 0) ≤ η)
    (hz : ∀ x, bad x = false →
      (∑ i, Z x i) = n ∧ lossL1 (empirical n (Y x)) (empirical n (Z x)) ≤ ε)
    (ht : 0 < t) (hu : 0 ≤ u) (sep : t + u + ε ≤ distance a p)
    (hα : ((n+2).choose 2 : ℝ) * falloff n u ≤ α) :
    1 - η - 6 * falloff n t ≤
      ∑ x, if pValue a n (Z x) ≤ α then P.mass x else 0 := by
  sorry

end ExactCycleTestChallenge
