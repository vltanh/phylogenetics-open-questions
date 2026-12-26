import Mathlib

noncomputable section
namespace SpiderPCAChallenge
section Defs
variable {α : Type*} [eqAlpha : DecidableEq α]

/-- Radius-zero representatives denote the same spine point. -/
structure Point (α : Type*) where
  ray : α
  radius : ℝ

structure Datum (α : Type*) where
  point : Point α
  weight : ℝ

def Valid (D : List (Datum α)) : Prop :=
  ∀ x ∈ D, 0 ≤ x.point.radius ∧ 0 ≤ x.weight

def squaredDistance (x y : Point α) : ℝ :=
  if x.ray = y.ray then (x.radius - y.radius)^2
  else (x.radius + y.radius)^2

def CrossMem (i j : α) (a b : ℝ) (x : Point α) : Prop :=
  (x.ray = i ∧ 0 ≤ x.radius ∧ x.radius ≤ a) ∨
  (x.ray = j ∧ 0 ≤ x.radius ∧ x.radius ≤ b)

def crossResidual (i j : α) (a b : ℝ) (x : Point α) : ℝ :=
  if x.ray = i then (max (x.radius - a) 0)^2
  else if x.ray = j then (max (x.radius - b) 0)^2 else x.radius^2

def withinResidual (i : α) (a b : ℝ) (x : Point α) : ℝ :=
  if x.ray = i then (max (a - x.radius) 0 + max (x.radius - b) 0)^2
  else (x.radius + a)^2

def total (D : List (Datum α)) : ℝ :=
  (D.map fun x => x.weight * x.point.radius^2).sum

def score (D : List (Datum α)) (i : α) : ℝ :=
  (D.map fun x => if x.point.ray = i then x.weight * x.point.radius^2 else 0).sum

def crossLoss (D : List (Datum α)) (i j : α) (a b : ℝ) : ℝ :=
  (D.map fun x => x.weight * crossResidual i j a b x.point).sum

def withinLoss (D : List (Datum α)) (i : α) (a b : ℝ) : ℝ :=
  (D.map fun x => x.weight * withinResidual i a b x.point).sum

def penalty (D : List (Datum α)) (i : α) (a : ℝ) : ℝ :=
  (D.map fun x => if x.point.ray = i then
    x.weight * (max (x.point.radius - a) 0)^2 else 0).sum

def TopPair (s : α → ℝ) (i j : α) : Prop :=
  i ≠ j ∧ ∀ k l, k ≠ l → s k + s l ≤ s i + s j

def Capped (D : List (Datum α)) (i : α) (a : ℝ) : Prop :=
  ∀ x ∈ D, x.point.ray = i → 0 < x.weight → x.point.radius ≤ a

/-- Zero is included, so the empty-ray convention is explicit. -/
def envelope (xs : List (Point α)) (j : α) : ℝ :=
  xs.foldr (fun x z => max (if x.ray = j then x.radius else 0) z) 0

def supportPoints (D : List (Datum α)) : List (Point α) :=
  (D.filter fun x => 0 < x.weight).map Datum.point

def supportEnvelope (D : List (Datum α)) (j : α) : ℝ := envelope (supportPoints D) j

def InBox (s lo hi : α → ℝ) : Prop := ∀ i, lo i ≤ s i ∧ s i ≤ hi i

def DominatesOutside (s : α → ℝ) (i j : α) : Prop :=
  ∀ k, k ≠ i → k ≠ j → s k ≤ s i ∧ s k ≤ s j

/-- The three-ray continuous witness has conditional Uniform(0,1) radius.
This is its evaluated integral objective; the integral bridge is stated in the paper. -/
def witnessProbability (i : Fin 3) : ℝ := if i = 0 then 1/2 else if i = 1 then 1/3 else 1/6

def witnessRisk (i j : Fin 3) (a b : ℝ) : ℝ :=
  ∑ k : Fin 3, witnessProbability k *
    (if k = i then (max (1-a) 0)^3 / 3
     else if k = j then (max (1-b) 0)^3 / 3 else 1/3)

/-- Squared projection distance to the image of a parametrized locus.
The parameter type is nonempty in every theorem using this definition. -/
def locusLoss {X W : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X] (b : W → X) (x : X) : ℝ :=
  (Metric.infDist x (Set.range b)) ^ 2

/-- A cell is retained when its empirical lower bound cannot be separated
from any competing empirical upper bound at the stated statistical/geometric errors. -/
def RetainedCell {G : Type*} (lo hi : G → ℝ) (t a : ℝ) (g : G) : Prop :=
  ∀ h, lo g ≤ hi h + 2 * t + a

/-- The finite union of retained parameter cells. No representative is selected. -/
def confidenceCells {Θ G : Type*} (near : Θ → G → Prop)
    (lo hi : G → ℝ) (t a : ℝ) : Set Θ :=
  {θ | ∃ g, near θ g ∧ RetainedCell lo hi t a g}

/-- The centered empirical mean. Samples need not have a common mean. -/
def centeredAverage {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {n : ℕ} (Y : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, (Y i ω - ∫ z, Y i z ∂μ)) / n
end Defs

section Geometry
variable {α : Type*} [eqAlpha : DecidableEq α]

lemma tail_le_sq {r a q : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hqa : q ≤ a) : (max (r-a) 0)^2 ≤ (r-q)^2 := by
  by_cases h : r ≤ a
  · rw [max_eq_right (by linarith : r-a ≤ 0)]
    nlinarith [sq_nonneg (r-q)]
  · rw [max_eq_left (by linarith : 0 ≤ r-a)]
    have hm := mul_nonneg (show 0 ≤ a-q by linarith) (show 0 ≤ 2*r-a-q by linarith)
    nlinarith

lemma tail_le_other {r a q : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hq : 0 ≤ q) : (max (r-a) 0)^2 ≤ (r+q)^2 := by
  by_cases h : r ≤ a
  · rw [max_eq_right (by linarith : r-a ≤ 0)]
    nlinarith [sq_nonneg (r+q)]
  · rw [max_eq_left (by linarith : 0 ≤ r-a)]
    have hm := mul_nonneg ha (show 0 ≤ r-a by linarith)
    nlinarith [sq_nonneg a, sq_nonneg q, mul_nonneg hr hq]

/-- The residual formula is the actual minimum squared spider distance. -/
theorem cross_projection (i j : α) (hij : i ≠ j) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (x : Point α) (hx : 0 ≤ x.radius) :
    (∀ y, CrossMem i j a b y → crossResidual i j a b x ≤ squaredDistance x y) ∧
    ∃ y, CrossMem i j a b y ∧ squaredDistance x y = crossResidual i j a b x := by
  constructor
  · intro y hy
    rcases hy with ⟨hy, hyr, hya⟩ | ⟨hy, hyr, hyb⟩
    · by_cases hxi : x.ray = i
      · simpa [crossResidual, squaredDistance, hy, hxi] using tail_le_sq hx ha hyr hya
      · by_cases hxj : x.ray = j
        · simpa [crossResidual, squaredDistance, hy, hxi, hxj, hij, Ne.symm hij] using tail_le_other hx hb hyr
        · simp only [crossResidual, hxi, hxj, hij, Ne.symm hij, if_false, squaredDistance, hy]
          nlinarith [sq_nonneg y.radius, mul_nonneg hx hyr]
    · by_cases hxi : x.ray = i
      · have hxy : x.ray ≠ j := by simpa [hxi] using hij
        simpa [crossResidual, squaredDistance, hy, hxi, hxy, hij] using tail_le_other hx ha hyr
      · by_cases hxj : x.ray = j
        · simpa [crossResidual, squaredDistance, hy, hxi, hxj, hij, Ne.symm hij] using tail_le_sq hx hb hyr hyb
        · simp only [crossResidual, hxi, hxj, hij, Ne.symm hij, if_false, squaredDistance, hy]
          nlinarith [sq_nonneg y.radius, mul_nonneg hx hyr]
  · by_cases hxi : x.ray = i
    · by_cases hxa : x.radius ≤ a
      · refine ⟨⟨i, x.radius⟩, Or.inl ⟨rfl, hx, hxa⟩, ?_⟩
        simp [squaredDistance, crossResidual, hxi, max_eq_right (by linarith : x.radius-a ≤ 0)]
      · refine ⟨⟨i, a⟩, Or.inl ⟨rfl, ha, le_rfl⟩, ?_⟩
        simp [squaredDistance, crossResidual, hxi, max_eq_left (by linarith : 0 ≤ x.radius-a)]
    · by_cases hxj : x.ray = j
      · by_cases hxb : x.radius ≤ b
        · refine ⟨⟨j, x.radius⟩, Or.inr ⟨rfl, hx, hxb⟩, ?_⟩
          simp [squaredDistance, crossResidual, hxi, hxj, hij, Ne.symm hij, max_eq_right (by linarith : x.radius-b ≤ 0)]
        · refine ⟨⟨j, b⟩, Or.inr ⟨rfl, hb, le_rfl⟩, ?_⟩
          simp [squaredDistance, crossResidual, hxi, hxj, hij, Ne.symm hij, max_eq_left (by linarith : 0 ≤ x.radius-b)]
      · refine ⟨⟨i, 0⟩, Or.inl ⟨rfl, le_rfl, ha⟩, ?_⟩
        simp [squaredDistance, crossResidual, hxi, hxj, hij, Ne.symm hij]

lemma penalty_nonneg (D : List (Datum α)) (hD : Valid D) (i : α) (a : ℝ) :
    0 ≤ penalty D i a := by
  apply List.sum_nonneg
  intro z hz
  rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
  split_ifs
  · exact mul_nonneg (hD x hx).2 (sq_nonneg _)
  · exact le_rfl

/-- Exact score reduction, including clipping costs. -/
theorem score_decomposition (D : List (Datum α)) (i j : α) (hij : i ≠ j) (a b : ℝ) :
    crossLoss D i j a b = total D - score D i - score D j + penalty D i a + penalty D j b := by
  induction D with
  | nil => simp [crossLoss, total, score, penalty]
  | cons x D ih =>
    by_cases hxi : x.point.ray = i
    · have hxj : x.point.ray ≠ j := by simpa [hxi] using hij
      simp only [crossLoss, total, score, penalty, List.map_cons, List.sum_cons] at *
      simp only [crossResidual, hxi, hxj, hij, Ne.symm hij, if_true, if_false] at *
      linarith
    · by_cases hxj : x.point.ray = j
      · simp only [crossLoss, total, score, penalty, List.map_cons, List.sum_cons] at *
        simp only [crossResidual, hxi, hxj, hij, Ne.symm hij, if_true, if_false] at *
        linarith
      · simp only [crossLoss, total, score, penalty, List.map_cons, List.sum_cons] at *
        simp only [crossResidual, hxi, hxj, hij, Ne.symm hij, if_true, if_false] at *
        linarith

lemma penalty_zero_iff (D : List (Datum α)) (hD : Valid D) (i : α) (a : ℝ) :
    penalty D i a = 0 ↔ Capped D i a := by
  induction D with
  | nil => simp [penalty, Capped]
  | cons x D ih =>
    have hx := hD x (by simp)
    have ht : Valid D := fun y hy => hD y (by simp [hy])
    have ih' := ih ht
    have hp := penalty_nonneg D ht i a
    by_cases hr : x.point.ray = i
    · have ht0 : 0 ≤ x.weight * (max (x.point.radius-a) 0)^2 := mul_nonneg hx.2 (sq_nonneg _)
      have hterm : x.weight * (max (x.point.radius-a) 0)^2 = 0 ↔
          (0 < x.weight → x.point.radius ≤ a) := by
        constructor
        · intro h hw
          have hh : (max (x.point.radius-a) 0)^2 = 0 := (mul_eq_zero.mp h).resolve_left (ne_of_gt hw)
          have hm : max (x.point.radius-a) 0 = 0 :=
            (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp hh
          have := le_max_left (x.point.radius-a) 0
          linarith
        · intro h
          by_cases hw : x.weight = 0
          · simp [hw]
          · have hwa : x.point.radius ≤ a := h (lt_of_le_of_ne hx.2 (Ne.symm hw))
            simp [max_eq_right (by linarith : x.point.radius-a ≤ 0)]
      simp only [penalty, List.map_cons, List.sum_cons, hr, if_true] at ⊢
      change x.weight * (max (x.point.radius-a) 0)^2 + penalty D i a = 0 ↔ _
      rw [add_eq_zero_iff_of_nonneg ht0 hp, hterm, ih']
      simp [Capped, hr]
    · change (if x.point.ray = i then x.weight * (max (x.point.radius-a) 0)^2 else 0) +
        penalty D i a = 0 ↔ Capped (x::D) i a
      rw [if_neg hr, zero_add, ih']
      simp [Capped, hr]

/-- The root-free, same-ray alternative cannot use a second ray's score. -/
theorem within_lower_bound (D : List (Datum α)) (hD : Valid D) (i : α)
    (a b : ℝ) (ha : 0 ≤ a) : total D - score D i ≤ withinLoss D i a b := by
  induction D with
  | nil => simp [total, score, withinLoss]
  | cons x D ih =>
    have hx := hD x (by simp)
    have ht : Valid D := fun y hy => hD y (by simp [hy])
    have hi := ih ht
    by_cases hr : x.point.ray = i
    · have hn : 0 ≤ x.weight * (max (a-x.point.radius) 0 + max (x.point.radius-b) 0)^2 :=
        mul_nonneg hx.2 (sq_nonneg _)
      simp only [total, score, withinLoss, List.map_cons, List.sum_cons] at *
      simp only [withinResidual, hr, if_true] at *
      linarith
    · have hsq : x.point.radius^2 ≤ (x.point.radius+a)^2 := by
        nlinarith [sq_nonneg a, mul_nonneg hx.1 ha]
      have hm := mul_le_mul_of_nonneg_left hsq hx.2
      simp only [total, score, withinLoss, List.map_cons, List.sum_cons] at *
      simp only [withinResidual, hr, if_false] at *
      linarith

/-- All endpoint extensions beyond the weighted support have identical loss. -/
theorem capped_loss (D : List (Datum α)) (hD : Valid D) (i j : α) (hij : i ≠ j)
    (a b : ℝ) (ha : Capped D i a) (hb : Capped D j b) :
    crossLoss D i j a b = total D - score D i - score D j := by
  rw [score_decomposition D i j hij, (penalty_zero_iff D hD i a).mpr ha,
    (penalty_zero_iff D hD j b).mpr hb]
  ring

/-- Sharp equality condition for the pair's ideal loss. -/
theorem loss_equality_iff (D : List (Datum α)) (hD : Valid D) (i j : α)
    (hij : i ≠ j) (a b : ℝ) :
    crossLoss D i j a b = total D - score D i - score D j ↔
      Capped D i a ∧ Capped D j b := by
  rw [score_decomposition D i j hij]
  have hi := penalty_nonneg D hD i a
  have hj := penalty_nonneg D hD j b
  constructor
  · intro h
    constructor
    · apply (penalty_zero_iff D hD i a).mp
      linarith
    · apply (penalty_zero_iff D hD j b).mp
      linarith
  · rintro ⟨ha, hb⟩
    rw [(penalty_zero_iff D hD i a).mpr ha, (penalty_zero_iff D hD j b).mpr hb]
    ring
end Geometry

section Envelope
variable {α : Type*} [eqAlpha : DecidableEq α]

lemma envelope_nonneg (xs : List (Point α)) (j : α) : 0 ≤ envelope xs j := by
  induction xs with
  | nil => simp [envelope]
  | cons x xs ih => exact le_trans ih (le_max_right _ _)

lemma radius_le_envelope (xs : List (Point α)) (j : α) (x : Point α)
    (hx : x ∈ xs) (hj : x.ray = j) : x.radius ≤ envelope xs j := by
  induction xs with
  | nil => simp at hx
  | cons y xs ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst y
      simpa [envelope, hj] using
        (le_max_left x.radius (envelope xs j))
    · exact (ih h).trans (le_max_right _ _)

lemma envelope_capped (D : List (Datum α)) (j : α) :
    Capped D j (envelope (D.map Datum.point) j) := by
  intro x hx hj _
  exact radius_le_envelope _ j x.point (List.mem_map.mpr ⟨x, hx, rfl⟩) hj

lemma envelope_le_bound (xs : List (Point α)) (j : α) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ x ∈ xs, x.ray = j → x.radius ≤ a) : envelope xs j ≤ a := by
  induction xs with
  | nil => simpa [envelope] using ha
  | cons x xs ih =>
    change max (if x.ray = j then x.radius else 0) (envelope xs j) ≤ a
    apply max_le
    · split_ifs with hj
      · exact h x (by simp) hj
      · exact ha
    · exact ih (fun y hy hj => h y (by simp [hy]) hj)

/-- The smallest admissible endpoint is exactly the positive-weight support maximum. -/
theorem canonical_cap_iff (D : List (Datum α)) (j : α) (a : ℝ) (ha : 0 ≤ a) :
    Capped D j a ↔ supportEnvelope D j ≤ a := by
  constructor
  · intro h
    apply envelope_le_bound _ j a ha
    intro y hy hj
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hx' := List.mem_filter.mp hx
    exact h x hx'.1 hj (of_decide_eq_true hx'.2)
  · intro h x hx hj hw
    have hm : x.point ∈ supportPoints D := by
      apply List.mem_map.mpr
      refine ⟨x, ?_, rfl⟩
      simp [hx, hw]
    exact (radius_le_envelope _ j x.point hm hj).trans h

/-- Resampling cannot enlarge any coordinate endpoint. -/
theorem resampling_envelope (xs ys : List (Point α))
    (h : ∀ y ∈ ys, y ∈ xs) (j : α) : envelope ys j ≤ envelope xs j := by
  induction ys with
  | nil => simpa [envelope] using envelope_nonneg xs j
  | cons y ys ih =>
    have hy : y ∈ xs := h y (by simp)
    have ht : ∀ z ∈ ys, z ∈ xs := fun z hz => h z (by simp [hz])
    change max (if y.ray = j then y.radius else 0) (envelope ys j) ≤ envelope xs j
    apply max_le
    · split_ifs with hj
      · exact radius_le_envelope xs j y hy hj
      · exact envelope_nonneg xs j
    · exact ih ht

lemma envelope_lt_iff (xs : List (Point α)) (j : α) (R : ℝ) (hR : 0 < R) :
    envelope xs j < R ↔ ∀ x ∈ xs, x.ray = j → x.radius < R := by
  induction xs with
  | nil => simp [envelope, hR]
  | cons x xs ih =>
    change max (if x.ray = j then x.radius else 0) (envelope xs j) < R ↔ _
    rw [max_lt_iff, ih]
    by_cases hj : x.ray = j <;> simp [hj, hR]

/-- Deterministic obstruction behind every endpoint percentile band. -/
theorem endpoint_band_misses (xs : List (Point α)) (j : α) (R : ℝ) (hR : 0 < R)
    (hxs : ∀ x ∈ xs, x.ray = j → x.radius < R) (C : Set ℝ)
    (hC : C ⊆ Set.Iic (envelope xs j)) : R ∉ C := by
  intro h
  exact (not_le_of_gt ((envelope_lt_iff xs j R hR).mpr hxs)) (hC h)

open MeasureTheory
/-- Exact zero coverage; sample size, dependence, and resample count are unrestricted. -/
theorem zero_endpoint_coverage {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (xs : Ω → List (Point α)) (j : α) (R : ℝ) (hR : 0 < R)
    (hxs : ∀ᵐ ω ∂μ, ∀ x ∈ xs ω, x.ray = j → x.radius < R)
    (C : Ω → Set ℝ) (hC : ∀ ω, C ω ⊆ Set.Iic (envelope (xs ω) j)) :
    μ {ω | R ∈ C ω} = 0 := by
  have hn : ∀ᵐ ω ∂μ, ¬ R ∈ C ω := by
    filter_upwards [hxs] with ω hω
    exact endpoint_band_misses (xs ω) j R hR hω (C ω) (hC ω)
  simpa only [not_not] using (ae_iff.mp hn)

/-- Calibrated upper endpoint: an exact maximum CDF gives an exact error probability.
The CDF hypothesis, rather than an unproved iid-model bridge, is explicit. -/
theorem calibrated_maximum_bound {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (M : Ω → ℝ) (R q : ℝ) (m : ℕ) (hR : 0 < R) (hq : 0 < q) (hq1 : q ≤ 1)
    (hCDF : ∀ t, 0 < t → t ≤ R → μ {ω | M ω < t} = (ENNReal.ofReal (t / R))^m) :
    μ {ω | M ω / q < R} = (ENNReal.ofReal q)^m := by
  have ht : 0 < R*q := mul_pos hR hq
  have htR : R*q ≤ R := by nlinarith
  have he : {ω | M ω / q < R} = {ω | M ω < R*q} := by
    ext ω
    exact div_lt_iff₀ hq
  rw [he, hCDF (R*q) ht htR]
  have hdiv : R*q / R = q := by field_simp [ne_of_gt hR]
  rw [hdiv]
end Envelope

section Scores
variable {α : Type*} [eqAlpha : DecidableEq α]

lemma score_nonneg (D : List (Datum α)) (hD : Valid D) (i : α) : 0 ≤ score D i := by
  apply List.sum_nonneg
  intro z hz
  rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
  split_ifs
  · exact mul_nonneg (hD x hx).2 (sq_nonneg _)
  · exact le_rfl

/-- The top-two condition is exactly dominance of every excluded ray. -/
theorem top_pair_iff (s : α → ℝ) (i j : α) (hij : i ≠ j) :
    TopPair s i j ↔ DominatesOutside s i j := by
  constructor
  · rintro ⟨_, h⟩ k hki hkj
    have h1 := h k j hkj
    have h2 := h i k (Ne.symm hki)
    constructor <;> linarith
  · intro h
    refine ⟨hij, ?_⟩
    intro k l hkl
    by_cases hki : k = i
    · subst k
      by_cases hlj : l = j
      · simp [hlj]
      · have hl := h l (Ne.symm hkl) hlj
        linarith
    · by_cases hkj : k = j
      · subst k
        by_cases hli : l = i
        · simp [hli, add_comm]
        · have hl := h l hli (Ne.symm hkl)
          linarith
      · have hk := h k hki hkj
        by_cases hli : l = i
        · simp only [hli]
          linarith
        · by_cases hlj : l = j
          · simp only [hlj]
            linarith
          · have hl := h l hli hlj
            linarith

/-- A maximizing ray pair exists for every finite spider with at least two rays. -/
theorem top_pair_exists [instFintypeα : Fintype α] (s : α → ℝ) (i j : α) (hij : i ≠ j) :
    ∃ a b, TopPair s a b := by
  let pairs : Finset (α × α) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hp : pairs.Nonempty := ⟨(i,j), by simp [pairs, hij]⟩
  obtain ⟨p, hpm, hmax⟩ := Finset.exists_max_image pairs (fun p => s p.1+s p.2) hp
  refine ⟨p.1, p.2, (Finset.mem_filter.mp hpm).2, ?_⟩
  intro k l hkl
  exact hmax (k,l) (by simp [pairs, hkl])

lemma single_le_top (s : α → ℝ) (hs : ∀ k, 0 ≤ s k) (i j : α)
    (ht : TopPair s i j) (k : α) : s k ≤ s i+s j := by
  have h := (top_pair_iff s i j ht.1).mp ht
  by_cases hki : k = i
  · subst k
    linarith [hs j]
  · by_cases hkj : k = j
    · subst k
      linarith [hs i]
    · have hk := h k hki hkj
      linarith [hs j]

/-- Global comparison with every crossing and every same-ray segment. -/
theorem global_fit (D : List (Datum α)) (hD : Valid D) (i j : α)
    (ht : TopPair (score D) i j) (a b : ℝ) (hi : Capped D i a) (hj : Capped D j b) :
    crossLoss D i j a b = total D-score D i-score D j ∧
    (∀ k l c d, k ≠ l → crossLoss D i j a b ≤ crossLoss D k l c d) ∧
    (∀ k c d, 0 ≤ c → crossLoss D i j a b ≤ withinLoss D k c d) := by
  have he := capped_loss D hD i j ht.1 a b hi hj
  refine ⟨he, ?_, ?_⟩
  · intro k l c d hkl
    rw [he, score_decomposition D k l hkl]
    have hp := ht.2 k l hkl
    have h1 := penalty_nonneg D hD k c
    have h2 := penalty_nonneg D hD l d
    linarith
  · intro k c d hc
    rw [he]
    have hs := single_le_top (score D) (score_nonneg D hD) i j ht k
    have hl := within_lower_bound D hD k c d hc
    linarith

/-- Necessity as well as sufficiency: no hidden endpoint optimizer is omitted. -/
theorem crossing_optimal_iff (D : List (Datum α)) (hD : Valid D) (i j : α)
    (hij : i ≠ j) (a b : ℝ) :
    (∀ k l c d, k ≠ l → 0 ≤ c → 0 ≤ d →
      crossLoss D i j a b ≤ crossLoss D k l c d) ↔
      TopPair (score D) i j ∧ Capped D i a ∧ Capped D j b := by
  constructor
  · intro h
    let E := fun k => envelope (D.map Datum.point) k
    have hcap := h i j (E i) (E j) hij (envelope_nonneg _ i) (envelope_nonneg _ j)
    have he := capped_loss D hD i j hij (E i) (E j) (envelope_capped D i) (envelope_capped D j)
    have hd := score_decomposition D i j hij a b
    have hi := penalty_nonneg D hD i a
    have hj := penalty_nonneg D hD j b
    have hbase : crossLoss D i j a b = total D-score D i-score D j := by linarith
    have hcaps := (loss_equality_iff D hD i j hij a b).mp hbase
    refine ⟨⟨hij, ?_⟩, hcaps⟩
    intro k l hkl
    have hg := h k l (E k) (E l) hkl (envelope_nonneg _ k) (envelope_nonneg _ l)
    have hek := capped_loss D hD k l hkl (E k) (E l) (envelope_capped D k) (envelope_capped D l)
    linarith
  · rintro ⟨ht, hi, hj⟩ k l c d hkl _ _
    exact (global_fit D hD i j ht a b hi hj).2.1 k l c d hkl

/-- Every single-ray segment is strictly worse when the selected pair has two positive scores. -/
theorem no_single_ray_optimum (D : List (Datum α)) (hD : Valid D) (i j : α)
    (ht : TopPair (score D) i j) (hi : 0 < score D i) (hj : 0 < score D j)
    (a b : ℝ) (hca : Capped D i a) (hcb : Capped D j b)
    (k : α) (c d : ℝ) (hc : 0 ≤ c) :
    crossLoss D i j a b < withinLoss D k c d := by
  rw [capped_loss D hD i j ht.1 a b hca hcb]
  have hw := within_lower_bound D hD k c d hc
  have hd := (top_pair_iff (score D) i j ht.1).mp ht
  by_cases hki : k = i
  · subst k
    linarith
  · by_cases hkj : k = j
    · subst k
      linarith
    · have hk := hd k hki hkj
      linarith

/-- An exact robust certificate, with necessity over the entire moment box. -/
theorem robust_pair_iff (lo hi : α → ℝ) (hbox : ∀ k, lo k ≤ hi k)
    (i j : α) (hij : i ≠ j) :
    (∀ s, InBox s lo hi → TopPair s i j) ↔
      (∀ k, k ≠ i → k ≠ j → hi k ≤ lo i ∧ hi k ≤ lo j) := by
  constructor
  · intro h k hki hkj
    let s := Function.update lo k (hi k)
    have hs : InBox s lo hi := by
      intro z
      by_cases hz : z = k
      · subst z
        simp [s, hbox]
      · simp [s, hz, hbox]
    have hd := (top_pair_iff s i j hij).mp (h s hs)
    simpa [s, hki, hkj, Ne.symm hki, Ne.symm hkj] using hd k hki hkj
  · intro h s hs
    apply (top_pair_iff s i j hij).mpr
    intro k hki hkj
    have hk := h k hki hkj
    exact ⟨(hs k).2.trans (hk.1.trans (hs i).1),
      (hs k).2.trans (hk.2.trans (hs j).1)⟩

/-- Gap stability for a fixed top pair; the factor two is explicit. -/
theorem gap_stability (s sh : α → ℝ) (i j : α) (hij : i ≠ j) (ε : ℝ)
    (herr : ∀ k, |sh k-s k| ≤ ε)
    (hgap : ∀ k, k ≠ i → k ≠ j → s k+2*ε ≤ s i ∧ s k+2*ε ≤ s j) :
    TopPair sh i j := by
  apply (top_pair_iff sh i j hij).mpr
  intro k hki hkj
  have hk := abs_le.mp (herr k)
  have hi := abs_le.mp (herr i)
  have hj := abs_le.mp (herr j)
  have hg := hgap k hki hkj
  constructor <;> linarith
end Scores

section Witness
lemma cube_max_nonneg (a : ℝ) : 0 ≤ (max (1-a) 0)^3 := pow_nonneg (le_max_right _ _) _

lemma cube_max_eq_zero (a : ℝ) : (max (1-a) 0)^3 = 0 ↔ 1 ≤ a := by
  rw [pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0)]
  constructor
  · intro h
    have := le_max_left (1-a) 0
    linarith
  · intro h
    exact max_eq_right (by linarith)

/-- The separated, genuinely branching population witness. -/
theorem witness_minimum (i j : Fin 3) (hij : i ≠ j) (a b : ℝ) :
    (1:ℝ)/18 ≤ witnessRisk i j a b := by
  have ha := cube_max_nonneg a
  have hb := cube_max_nonneg b
  fin_cases i <;> fin_cases j <;>
    norm_num [witnessRisk, witnessProbability, Fin.sum_univ_succ] at hij <;>
    norm_num [witnessRisk, witnessProbability, Fin.sum_univ_succ] <;> nlinarith

/-- Up to order, every minimizing pair uses rays 0 and 1 and reaches radius one. -/
theorem witness_equality (i j : Fin 3) (hij : i ≠ j) (a b : ℝ) :
    witnessRisk i j a b = (1:ℝ)/18 ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧ 1 ≤ a ∧ 1 ≤ b := by
  have ha := cube_max_nonneg a
  have hb := cube_max_nonneg b
  have hza := cube_max_eq_zero a
  have hzb := cube_max_eq_zero b
  constructor
  · intro he
    have hp : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
      fin_cases i <;> fin_cases j <;>
        norm_num [witnessRisk, witnessProbability, Fin.sum_univ_succ] at hij <;>
        norm_num [witnessRisk, witnessProbability, Fin.sum_univ_succ] at he <;>
        norm_num <;> nlinarith
    have hz : (max (1-a) 0)^3 = 0 ∧ (max (1-b) 0)^3 = 0 := by
      rcases hp with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · norm_num [witnessRisk, witnessProbability, Fin.sum_univ_succ, hi, hj] at he
        constructor <;> nlinarith
      · norm_num [witnessRisk, witnessProbability, Fin.sum_univ_succ, hi, hj] at he
        constructor <;> nlinarith
    exact ⟨hp, hza.mp hz.1, hzb.mp hz.2⟩
  · rintro ⟨hp, ha1, hb1⟩
    rcases hp with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
      norm_num [witnessRisk, witnessProbability, Fin.sum_univ_succ, hi, hj,
        hza.mpr ha1, hzb.mpr hb1]
end Witness

section Locus
/-- A directed matching between two parametrized sets controls their distance functions. -/
theorem locus_residual_comparison {X W Z : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    [instNonemptyW : Nonempty W] [instNonemptyZ : Nonempty Z] (b : W → X) (c : Z → X) (x : X) (ρ : ℝ)
    (hmatch : ∀ z, ∃ w, dist (c z) (b w) ≤ ρ) :
    Metric.infDist x (Set.range b) ≤ Metric.infDist x (Set.range c) + ρ := by
  have hne : (Set.range c).Nonempty := Set.range_nonempty c
  have hsub : Metric.infDist x (Set.range b) - ρ ≤ Metric.infDist x (Set.range c) := by
    apply (Metric.le_infDist hne).2
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := hmatch z
    have h₁ := Metric.infDist_le_dist_of_mem (x := x) (s := Set.range b) ⟨w, rfl⟩
    have h₂ := dist_triangle x (c z) (b w)
    linarith
  linarith

/-- In particular, paired vertex perturbations inherited by barycenters control whole loci. -/
theorem locus_hausdorff_bound {X W : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    (b c : W → X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmatch : ∀ w, dist (b w) (c w) ≤ δ) :
    Metric.hausdorffDist (Set.range b) (Set.range c) ≤ δ := by
  apply Metric.hausdorffDist_le_of_mem_dist hδ
  · rintro _ ⟨w, rfl⟩
    exact ⟨c w, ⟨w, rfl⟩, hmatch w⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨b w, ⟨w, rfl⟩, by simpa [dist_comm] using hmatch w⟩

lemma square_error_bound {a b D ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haD : a ≤ D) (hbD : b ≤ D) (hρ : 0 ≤ ρ) (hab : |a - b| ≤ ρ) :
    |a ^ 2 - b ^ 2| ≤ 2 * D * ρ := by
  calc
    |a ^ 2 - b ^ 2| = |a - b| * (a + b) := by
      rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring,
        abs_mul, abs_of_nonneg (add_nonneg ha hb)]
    _ ≤ ρ * (2 * D) := mul_le_mul hab (by linarith) (add_nonneg ha hb) hρ
    _ = 2 * D * ρ := by ring

/-- Projection-loss stability needs neither a unique projection nor a convex locus. -/
theorem locus_loss_stability {X W Z : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    [instNonemptyW : Nonempty W] [instNonemptyZ : Nonempty Z] (b : W → X) (c : Z → X) (x : X)
    {D ρ : ℝ} (hρ : 0 ≤ ρ)
    (hb : ∀ w, dist x (b w) ≤ D) (hc : ∀ z, dist x (c z) ≤ D)
    (hbc : ∀ w, ∃ z, dist (b w) (c z) ≤ ρ)
    (hcb : ∀ z, ∃ w, dist (c z) (b w) ≤ ρ) :
    |locusLoss b x - locusLoss c x| ≤ 2 * D * ρ := by
  have h₁ := locus_residual_comparison b c x ρ hcb
  have h₂ := locus_residual_comparison c b x ρ hbc
  have hbd : Metric.infDist x (Set.range b) ≤ D := by
    let w : W := Classical.choice inferInstance
    exact (Metric.infDist_le_dist_of_mem (x := x) (Set.mem_range_self w : b w ∈ Set.range b)).trans (hb w)
  have hcd : Metric.infDist x (Set.range c) ≤ D := by
    let z : Z := Classical.choice inferInstance
    exact (Metric.infDist_le_dist_of_mem (x := x) (Set.mem_range_self z : c z ∈ Set.range c)).trans (hc z)
  exact square_error_bound Metric.infDist_nonneg Metric.infDist_nonneg hbd hcd hρ
    (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- The weighted barycenter objective is 4S-Lipschitz on a ball of radius S. -/
theorem weighted_objective_lipschitz {X I : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X] [instFintypeI : Fintype I]
    (w : I → ℝ) (v : I → X) (o z y : X) {S : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hv : ∀ i, dist (v i) o ≤ S) (hz : dist z o ≤ S) (hy : dist y o ≤ S) :
    |(∑ i, w i * dist z (v i) ^ 2) - (∑ i, w i * dist y (v i) ^ 2)| ≤
      4 * S * dist z y := by
  have hpoint (i : I) : |dist z (v i) ^ 2 - dist y (v i) ^ 2| ≤ 4 * S * dist z y := by
    have hzv : dist z (v i) ≤ 2 * S := by
      have h := dist_triangle z o (v i)
      rw [dist_comm o (v i)] at h
      have hv' := hv i
      linarith
    have hyv : dist y (v i) ≤ 2 * S := by
      have h := dist_triangle y o (v i)
      rw [dist_comm o (v i)] at h
      have hv' := hv i
      linarith
    have hdiff : |dist z (v i) - dist y (v i)| ≤ dist z y := by
      have h₁ := dist_triangle z y (v i)
      have h₂ := dist_triangle y z (v i)
      rw [dist_comm y z] at h₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h := square_error_bound dist_nonneg dist_nonneg hzv hyv dist_nonneg hdiff
    nlinarith
  calc
    _ = |∑ i, w i * (dist z (v i) ^ 2 - dist y (v i) ^ 2)| := by
      congr 1
      simp only [mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |w i * (dist z (v i) ^ 2 - dist y (v i) ^ 2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, w i * |dist z (v i) ^ 2 - dist y (v i) ^ 2| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (hw i)]
    _ ≤ ∑ i, w i * (4 * S * dist z y) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hw i))
    _ = 4 * S * dist z y := by rw [← Finset.sum_mul, hsum, one_mul]

/-- A finite spatial minimization converts a Lipschitz objective error into a squared
distance error using the CAT(0) barycenter variance inequality. -/
theorem barycenter_net_certificate {X : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    (F : X → ℝ) (b near best : X) {L h β : ℝ} (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (hvariance : dist best b ^ 2 ≤ F best - F b)
    (hnear : dist near b ≤ h) (hlip : F near - F b ≤ L * dist near b)
    (hbest : F best ≤ F near) (hmesh : L * h ≤ β ^ 2) :
    dist best b ≤ β := by
  have hmul : L * dist near b ≤ L * h := mul_le_mul_of_nonneg_left hnear hL
  have hdist := dist_nonneg (x := best) (y := b)
  nlinarith

/-- Combining a simplex net with certified approximate barycenters gives two-sided
matching of the full locus and a finite set. -/
theorem approximate_locus_matching {X W G : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    (b : W → X) (weights : G → W) (approx : G → X) {κ β : ℝ}
    (hκ : 0 ≤ κ)
    (hnet : ∀ w, ∃ g, dist (b w) (b (weights g)) ≤ κ)
    (happrox : ∀ g, dist (approx g) (b (weights g)) ≤ β) :
    (∀ w, ∃ g, dist (b w) (approx g) ≤ κ + β) ∧
    (∀ g, ∃ w, dist (approx g) (b w) ≤ κ + β) := by
  constructor
  · intro w
    obtain ⟨g, hg⟩ := hnet w
    refine ⟨g, ?_⟩
    have htri := dist_triangle (b w) (b (weights g)) (approx g)
    have he := happrox g
    rw [dist_comm (approx g) (b (weights g))] at he
    linarith
  · intro g
    exact ⟨weights g, (happrox g).trans (by linarith)⟩

/-- Shrinking a candidate to a subset which retains all projections preserves loss. -/
theorem trimming_preserves_loss {X : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    (S T : Set X) (π : X → X) (x : X) (hsub : T ⊆ S)
    (hproj : π x ∈ T) (hnearest : dist x (π x) = Metric.infDist x S) :
    Metric.infDist x T = Metric.infDist x S := by
  apply le_antisymm
  · exact (Metric.infDist_le_dist_of_mem hproj).trans_eq hnearest
  · exact Metric.infDist_le_infDist_of_subset hsub ⟨π x, hproj⟩

/-- Bounded population risk and nonexpansive projection locate every projected support
point in the ball of radius 3R. CAT(0) segment projection supplies the hypotheses. -/
theorem projection_three_radius_bound {X : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    [instMeasurableSpaceX : MeasurableSpace X] (μ : MeasureTheory.Measure X) [instIsProbabilityMeasureμ : MeasureTheory.IsProbabilityMeasure μ]
    (S : Set X) (π : X → X) (o : X) {R : ℝ} (hR : 0 ≤ R)
    (hsupport : ∀ᵐ x ∂μ, dist x o ≤ R)
    (hint : MeasureTheory.Integrable (fun x => (Metric.infDist x S) ^ 2) μ)
    (hrisk : (∫ x, (Metric.infDist x S) ^ 2 ∂μ) ≤ R ^ 2)
    (hnearest : dist o (π o) = Metric.infDist o S)
    (hnonexp : ∀ x, dist (π x) (π o) ≤ dist x o) :
    ∀ x, dist x o ≤ R → dist (π x) o ≤ 3 * R := by
  let a := Metric.infDist o S
  have hpoint : ∀ᵐ x ∂μ, (max (a - R) 0) ^ 2 ≤ (Metric.infDist x S) ^ 2 := by
    filter_upwards [hsupport] with x hx
    have htri := Metric.infDist_le_infDist_add_dist (x := o) (y := x) (s := S)
    rw [dist_comm o x] at htri
    have hr0 : 0 ≤ Metric.infDist x S := Metric.infDist_nonneg
    have hm : max (a - R) 0 ≤ Metric.infDist x S := max_le (by dsimp [a]; linarith) hr0
    have hm0 : 0 ≤ max (a - R) 0 := le_max_right _ _
    nlinarith
  have hlower : (max (a - R) 0) ^ 2 ≤ ∫ x, (Metric.infDist x S) ^ 2 ∂μ := by
    simpa using MeasureTheory.integral_mono_ae
      (MeasureTheory.integrable_const ((max (a - R) 0) ^ 2)) hint hpoint
  have hm0 : 0 ≤ max (a - R) 0 := le_max_right _ _
  have hmR : max (a - R) 0 ≤ R := by nlinarith
  have hmax := le_max_left (a - R) 0
  have ha : a ≤ 2 * R := by linarith
  intro x hx
  have htri := dist_triangle (π x) (π o) o
  have hcontr := hnonexp x
  have horigin : dist (π o) o = a := by simpa [a, dist_comm] using hnearest
  rw [horigin] at htri
  linarith

/-- Compact reduction proves existence without assuming an unconstrained optimizer. -/
theorem compact_reduction_attains {Θ : Type*} [instTopologicalSpaceΘ : TopologicalSpace Θ]
    (K : Set Θ) (F : Θ → ℝ) (hK : IsCompact K) (hne : K.Nonempty)
    (hF : ContinuousOn F K) (hreduce : ∀ θ, ∃ v ∈ K, F v ≤ F θ) :
    ∃ v ∈ K, ∀ θ, F v ≤ F θ := by
  obtain ⟨v, hvK, hv⟩ := hK.exists_isMinOn hne hF
  refine ⟨v, hvK, ?_⟩
  intro θ
  obtain ⟨w, hwK, hw⟩ := hreduce θ
  exact (isMinOn_iff.mp hv w hwK).trans hw
end Locus

section Confidence
/-- The elementary uniform-net extension includes one approximation error for each risk. -/
theorem net_uniform_deviation {Θ G : Type*} (P E : Θ → ℝ) (center : G → Θ)
    (near : Θ → G → Prop) {a t : ℝ}
    (hcover : ∀ θ, ∃ g, near θ g)
    (hP : ∀ θ g, near θ g → |P θ - P (center g)| ≤ a)
    (hE : ∀ θ g, near θ g → |E θ - E (center g)| ≤ a)
    (hgrid : ∀ g, |E (center g) - P (center g)| ≤ t) :
    ∀ θ, |E θ - P θ| ≤ t + 2 * a := by
  intro θ
  obtain ⟨g, hg⟩ := hcover θ
  have hp := abs_le.mp (hP θ g hg)
  have he := abs_le.mp (hE θ g hg)
  have hn := abs_le.mp (hgrid g)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform risk control covers the entire argmin set, not only one selected minimizer. -/
theorem argmin_risk_confidence {Θ : Type*} (P E : Θ → ℝ) {ε : ℝ}
    (hdev : ∀ θ, |E θ - P θ| ≤ ε) :
    (∀ θ, (∀ v, P θ ≤ P v) → ∀ v, E θ ≤ E v + 2 * ε) ∧
    (∀ θ θstar, (∀ v, E θ ≤ E v + 2 * ε) →
      P θ ≤ P θstar + 4 * ε) := by
  constructor
  · intro θ hmin v
    have hθ := abs_le.mp (hdev θ)
    have hv := abs_le.mp (hdev v)
    have hm := hmin v
    linarith
  · intro θ θstar hkeep
    have hθ := abs_le.mp (hdev θ)
    have hs := abs_le.mp (hdev θstar)
    have hk := hkeep θstar
    linarith

/-- Exact cell rule: no population minimizer is lost on the finite-grid good event. -/
theorem confidence_cells_cover {Θ G : Type*} (P : Θ → ℝ) (E lo hi : G → ℝ)
    (center : G → Θ) (near : Θ → G → Prop) {a t : ℝ}
    (hcover : ∀ θ, ∃ g, near θ g)
    (hlocal : ∀ θ g, near θ g → |P θ - P (center g)| ≤ a)
    (hgrid : ∀ g, |E g - P (center g)| ≤ t)
    (hinterval : ∀ g, lo g ≤ E g ∧ E g ≤ hi g) :
    ∀ θstar, (∀ θ, P θstar ≤ P θ) → θstar ∈ confidenceCells near lo hi t a := by
  intro θstar hmin
  obtain ⟨g, hg⟩ := hcover θstar
  refine ⟨g, hg, ?_⟩
  intro h
  have hloc := abs_le.mp (hlocal θstar g hg)
  have hcg := abs_le.mp (hgrid g)
  have hch := abs_le.mp (hgrid h)
  have hig := hinterval g
  have hih := hinterval h
  have hm := hmin (center h)
  linarith

/-- Every retained cell also has a quantitative population-risk certificate. -/
theorem confidence_cells_excess {Θ G : Type*} (P : Θ → ℝ) (E lo hi : G → ℝ)
    (center : G → Θ) (near : Θ → G → Prop) {a t η : ℝ}
    (hcover : ∀ θ, ∃ g, near θ g)
    (hlocal : ∀ θ g, near θ g → |P θ - P (center g)| ≤ a)
    (hgrid : ∀ g, |E g - P (center g)| ≤ t)
    (hinterval : ∀ g, lo g ≤ E g ∧ E g ≤ hi g)
    (hwidth : ∀ g, hi g - lo g ≤ η) :
    ∀ θ θstar, θ ∈ confidenceCells near lo hi t a →
      P θ ≤ P θstar + 4 * t + 3 * a + 2 * η := by
  rintro θ θstar ⟨g, hg, hkeep⟩
  obtain ⟨h, hh⟩ := hcover θstar
  have hlocg := abs_le.mp (hlocal θ g hg)
  have hloch := abs_le.mp (hlocal θstar h hh)
  have hcg := abs_le.mp (hgrid g)
  have hch := abs_le.mp (hgrid h)
  have hig := hinterval g
  have hih := hinterval h
  have hwg := hwidth g
  have hwh := hwidth h
  have hk := hkeep h
  linarith

/-- A model-specific margin converts the risk certificate into a geometric one. -/
theorem confidence_cells_margin {Θ G : Type*} (P : Θ → ℝ) (θstar : Θ)
    (near : Θ → G → Prop) (lo hi : G → ℝ) (t a η : ℝ)
    (distanceToTarget : Θ → ℝ) {r gap : ℝ}
    (hregret : ∀ θ ∈ confidenceCells near lo hi t a,
      P θ ≤ P θstar + 4 * t + 3 * a + 2 * η)
    (hmargin : ∀ θ, r ≤ distanceToTarget θ → P θstar + gap ≤ P θ)
    (hgap : 4 * t + 3 * a + 2 * η < gap) :
    ∀ θ ∈ confidenceCells near lo hi t a, distanceToTarget θ < r := by
  intro θ hθ
  by_contra hn
  have hm := hmargin θ (le_of_not_gt hn)
  have hr := hregret θ hθ
  linarith

open scoped NNReal
open MeasureTheory ProbabilityTheory

/-- Two-sided sub-Gaussian tail bound, with the actual measure in the conclusion. -/
theorem subgaussian_absolute_tail {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [instIsProbabilityMeasureμ : IsProbabilityMeasure μ] (Z : Ω → ℝ) {c : ℝ≥0}
    (hZ : HasSubgaussianMGF Z c μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < |Z ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * c)) := by
  have hsub : {ω | t < |Z ω|} ⊆ {ω | t ≤ Z ω} ∪ {ω | t ≤ (-Z) ω} := by
    intro ω hω
    by_cases hz : 0 ≤ Z ω
    · exact Or.inl (le_of_lt (by simpa [abs_of_nonneg hz] using hω))
    · exact Or.inr (le_of_lt (by simpa [abs_of_neg (lt_of_not_ge hz)] using hω))
  have hp := hZ.measure_ge_le ht
  have hm := hZ.neg.measure_ge_le ht
  calc
    μ.real {ω | t < |Z ω|} ≤ μ.real ({ω | t ≤ Z ω} ∪ {ω | t ≤ (-Z) ω}) :=
      measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ Z ω} + μ.real {ω | t ≤ (-Z) ω} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-t ^ 2 / (2 * c)) := by linarith

set_option maxHeartbeats 500000 in
/-- Hoeffding's inequality for a centered bounded empirical average. -/
theorem bounded_average_tail {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [instIsProbabilityMeasureμ : IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (Y : Fin n → Ω → ℝ) {B t : ℝ} (hB : 0 < B) (ht : 0 ≤ t)
    (hindep : iIndepFun Y μ) (hmeas : ∀ i, AEMeasurable (Y i) μ)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc 0 B) :
    μ.real {ω | t < |centeredAverage μ Y ω|} ≤
      2 * Real.exp (-2 * n * t ^ 2 / B ^ 2) := by
  classical
  let c : ℝ≥0 := (‖B - 0‖₊ / 2) ^ 2
  have hsubG (i : Fin n) : HasSubgaussianMGF (fun ω => Y i ω - ∫ z, Y i z ∂μ) c μ :=
    hasSubgaussianMGF_of_mem_Icc (hmeas i) (hbound i)
  have hindep' : iIndepFun (fun i ω => Y i ω - ∫ z, Y i z ∂μ) μ := by
    exact hindep.comp (fun i x => x - ∫ z, Y i z ∂μ) (fun _ => by fun_prop)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep'
    (s := Finset.univ) (c := fun _ => c) (fun i _ => hsubG i)
  have havg := hsum.const_mul (1 / (n : ℝ))
  have htail := subgaussian_absolute_tail μ _ havg ht
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hBR : B ≠ 0 := ne_of_gt hB
  have hc : (c : ℝ) = (B / 2) ^ 2 := by
    simp [c, Real.norm_eq_abs, abs_of_pos hB]
  have htail' : μ.real {ω | t < |centeredAverage μ Y ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((1 / (n : ℝ)) ^ 2 * ((n : ℝ) * (c : ℝ))))) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_apply] at htail
    have hcN : (((n : ℝ≥0) : ℝ)) = n := by simp
    have hp : ((⟨(1 / (n : ℝ)) ^ 2, sq_nonneg _⟩ * ((n : ℝ≥0) * c) : ℝ≥0) : ℝ) =
        (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * (c : ℝ)) := by
      change (1 / (n : ℝ)) ^ 2 * (((n : ℝ≥0) : ℝ) * (c : ℝ)) = _
      rw [hcN]
    rw [hp] at htail
    simpa only [centeredAverage, one_div, div_eq_mul_inv, mul_one, hcN, mul_comm] using htail
  calc
    μ.real {ω | t < |centeredAverage μ Y ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((1 / (n : ℝ)) ^ 2 * ((n : ℝ) * (c : ℝ))))) := htail'
    _ = 2 * Real.exp (-2 * n * t ^ 2 / B ^ 2) := by
      rw [hc]
      congr 2
      field_simp [hnR, hBR]
      <;> ring

/-- Centering by individual expectations equals empirical loss minus population risk
when all sample coordinates have that population risk. -/
theorem centered_average_common_mean {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} (hn : 0 < n) (Y : Fin n → Ω → ℝ) (m : ℝ)
    (hmean : ∀ i, (∫ z, Y i z ∂μ) = m) :
    ∀ ω, centeredAverage μ Y ω = (∑ i, Y i ω) / n - m := by
  intro ω
  simp only [centeredAverage, hmean, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp [hnR]
  <;> ring

/-- Finite union bound over all grid configurations, with no independence between them. -/
theorem finite_grid_tail {Ω G : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω] [instFintypeG : Fintype G]
    (μ : Measure Ω) [instIsProbabilityMeasureμ : IsProbabilityMeasure μ] (error : G → Ω → ℝ) (t b : ℝ)
    (htail : ∀ g, μ.real {ω | t < |error g ω|} ≤ b) :
    μ.real {ω | ∃ g, t < |error g ω|} ≤ Fintype.card G * b := by
  have hset : {ω | ∃ g, t < |error g ω|} = ⋃ g, {ω | t < |error g ω|} := by
    ext ω
    simp
  rw [hset]
  calc
    μ.real (⋃ g, {ω | t < |error g ω|}) ≤ ∑ g, μ.real {ω | t < |error g ω|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _g : G, b := Finset.sum_le_sum (fun g _ => htail g)
    _ = Fintype.card G * b := by simp

/-- The finite-grid event gives simultaneous coverage of every population minimizer,
even when minimizers or numerical intervals depend nonuniquely on the data. -/
theorem confidence_cells_coverage_probability {Ω Θ G : Type*}
    [instMeasurableSpaceΩ : MeasurableSpace Ω] [instFintypeG : Fintype G] (μ : Measure Ω) [instIsProbabilityMeasureμ : IsProbabilityMeasure μ]
    (P : Θ → ℝ) (E lo hi : Ω → G → ℝ) (center : G → Θ)
    (near : Θ → G → Prop) {a t b : ℝ}
    (hcover : ∀ θ, ∃ g, near θ g)
    (hlocal : ∀ θ g, near θ g → |P θ - P (center g)| ≤ a)
    (hinterval : ∀ ω g, lo ω g ≤ E ω g ∧ E ω g ≤ hi ω g)
    (htail : ∀ g, μ.real {ω | t < |E ω g - P (center g)|} ≤ b) :
    μ.real {ω | ¬ ∀ θstar, (∀ θ, P θstar ≤ P θ) →
      θstar ∈ confidenceCells near (lo ω) (hi ω) t a} ≤ Fintype.card G * b := by
  have hsub : {ω | ¬ ∀ θstar, (∀ θ, P θstar ≤ P θ) →
      θstar ∈ confidenceCells near (lo ω) (hi ω) t a} ⊆
      {ω | ∃ g, t < |E ω g - P (center g)|} := by
    intro ω hω
    by_contra hnot
    have hgrid : ∀ g, |E ω g - P (center g)| ≤ t := by
      intro g
      exact le_of_not_gt (fun hg => hnot ⟨g, hg⟩)
    exact hω (confidence_cells_cover P (E ω) (lo ω) (hi ω) center near
      hcover hlocal hgrid (hinterval ω))
  exact (measureReal_mono hsub).trans (finite_grid_tail μ _ t b htail)

/-- End-to-end finite-sample coverage: bounded independent observations, literal
empirical averages, numerical intervals, and a geometric net imply the stated bound. -/
theorem bounded_loss_confidence_coverage {Ω Θ G : Type*}
    [instMeasurableSpaceΩ : MeasurableSpace Ω] [instFintypeG : Fintype G] (μ : Measure Ω) [instIsProbabilityMeasureμ : IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (Y : G → Fin n → Ω → ℝ)
    (P : Θ → ℝ) (lo hi : Ω → G → ℝ) (center : G → Θ)
    (near : Θ → G → Prop) {a t B : ℝ} (hB : 0 < B) (ht : 0 ≤ t)
    (hcover : ∀ θ, ∃ g, near θ g)
    (hlocal : ∀ θ g, near θ g → |P θ - P (center g)| ≤ a)
    (hindep : ∀ g, iIndepFun (Y g) μ)
    (hmeas : ∀ g i, AEMeasurable (Y g i) μ)
    (hbound : ∀ g i, ∀ᵐ ω ∂μ, Y g i ω ∈ Set.Icc 0 B)
    (hmean : ∀ g i, (∫ z, Y g i z ∂μ) = P (center g))
    (hinterval : ∀ ω g, lo ω g ≤ (∑ i, Y g i ω) / n ∧
      (∑ i, Y g i ω) / n ≤ hi ω g) :
    μ.real {ω | ¬ ∀ θstar, (∀ θ, P θstar ≤ P θ) →
      θstar ∈ confidenceCells near (lo ω) (hi ω) t a} ≤
        2 * Fintype.card G * Real.exp (-2 * n * t ^ 2 / B ^ 2) := by
  have htail (g : G) :
      μ.real {ω | t < |(∑ i, Y g i ω) / n - P (center g)|} ≤
        2 * Real.exp (-2 * n * t ^ 2 / B ^ 2) := by
    have h := bounded_average_tail μ hn (Y g) hB ht (hindep g) (hmeas g) (hbound g)
    simpa only [centered_average_common_mean μ hn (Y g) (P (center g)) (hmean g)] using h
  have h := confidence_cells_coverage_probability μ P
    (fun ω g => (∑ i, Y g i ω) / n) lo hi center near
    hcover hlocal hinterval htail
  calc
    _ ≤ Fintype.card G * (2 * Real.exp (-2 * n * t ^ 2 / B ^ 2)) := h
    _ = 2 * Fintype.card G * Real.exp (-2 * n * t ^ 2 / B ^ 2) := by ring
end Confidence

end SpiderPCAChallenge
