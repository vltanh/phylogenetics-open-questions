import Mathlib

/-! Elementary metric calculations for the explicit cubical corridor. -/

noncomputable section
namespace VistalDegree

def norm2 (x y : ℝ) : ℝ := Real.sqrt (x ^ 2 + y ^ 2)

lemma norm2_nonneg (x y : ℝ) : 0 ≤ norm2 x y := Real.sqrt_nonneg _

lemma norm2_sq (x y : ℝ) : norm2 x y ^ 2 = x ^ 2 + y ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma norm2_pos {x y : ℝ} (hx : 0 < x) : 0 < norm2 x y := by
  apply Real.sqrt_pos.2
  nlinarith [sq_nonneg y]

lemma dot_le_norm2 (a b c d : ℝ) :
    a * c + b * d ≤ norm2 a b * norm2 c d := by
  have hn := mul_nonneg (norm2_nonneg a b) (norm2_nonneg c d)
  have hid : (norm2 a b * norm2 c d) ^ 2 - (a * c + b * d) ^ 2 =
      (a * d - b * c) ^ 2 := by
    rw [mul_pow, norm2_sq, norm2_sq]
    ring
  nlinarith [sq_nonneg (a * d - b * c)]

lemma norm2_triangle (a b c d : ℝ) :
    norm2 (a + c) (b + d) ≤ norm2 a b + norm2 c d := by
  have hdot := dot_le_norm2 a b c d
  have h1 := norm2_sq a b
  have h2 := norm2_sq c d
  have h3 := norm2_sq (a + c) (b + d)
  have hn1 := norm2_nonneg a b
  have hn2 := norm2_nonneg c d
  have hn3 := norm2_nonneg (a + c) (b + d)
  nlinarith

lemma norm2_scale {s : ℝ} (hs : 0 ≤ s) (a b : ℝ) :
    norm2 (s * a) (s * b) = s * norm2 a b := by
  have h1 := norm2_sq (s * a) (s * b)
  have h2 := norm2_sq a b
  have h3 : (s * norm2 a b) ^ 2 = (s * a) ^ 2 + (s * b) ^ 2 := by
    rw [mul_pow, h2]
    ring
  have hn1 := norm2_nonneg (s * a) (s * b)
  have hn2 := mul_nonneg hs (norm2_nonneg a b)
  nlinarith

/-- Folding a normal two-plane to its radial half-line does not increase a segment. -/
theorem radial_fold_nonexpanding (a b c d w : ℝ) :
    Real.sqrt ((norm2 a b - norm2 c d) ^ 2 + w) ≤
      Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2 + w) := by
  apply Real.sqrt_le_sqrt
  have hdot := dot_le_norm2 a b c d
  have h1 := norm2_sq a b
  have h2 := norm2_sq c d
  nlinarith

/-- Endpoint-capped folding maps the whole new cube into the required finite collar. -/
theorem capped_radial_fold_nonexpanding (a b c d r w : ℝ) :
    Real.sqrt ((min (norm2 a b) r - min (norm2 c d) r) ^ 2 + w) ≤
      Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2 + w) := by
  have hc : |min (norm2 a b) r - min (norm2 c d) r| ≤
      |norm2 a b - norm2 c d| := by
    simpa using abs_min_sub_min_le_max (norm2 a b) r (norm2 c d) r
  have hsq : (min (norm2 a b) r - min (norm2 c d) r) ^ 2 ≤
      (norm2 a b - norm2 c d) ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 hc
  exact (Real.sqrt_le_sqrt (add_le_add_left hsq w)).trans
    (radial_fold_nonexpanding a b c d w)

theorem capped_radial_fold_range {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    0 ≤ min (norm2 a b) r ∧ min (norm2 a b) r ≤ r := by
  exact ⟨le_min (norm2_nonneg _ _) hr, min_le_right _ _⟩

theorem capped_radial_section_inverse {r ρ : ℝ} (hr : 0 < r)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ r) (a b : ℝ) (hendpoint : norm2 a b = r) :
    min (norm2 ((ρ / r) * a) ((ρ / r) * b)) r = ρ := by
  rw [norm2_scale (div_nonneg hρ0 hr.le), hendpoint,
    div_mul_cancel₀ _ (ne_of_gt hr), min_eq_left hρ1]

/-- A radial section is exactly isometric along a fixed ray. -/
theorem radial_section_exact (a b s t : ℝ) :
    norm2 ((s - t) * a) ((s - t) * b) = |s - t| * norm2 a b := by
  have h1 := norm2_sq ((s - t) * a) ((s - t) * b)
  have h2 := norm2_sq a b
  have h3 : (|s - t| * norm2 a b) ^ 2 =
      ((s - t) * a) ^ 2 + ((s - t) * b) ^ 2 := by
    rw [mul_pow, sq_abs, h2]
    ring
  have hn1 := norm2_nonneg ((s - t) * a) ((s - t) * b)
  have hn2 := mul_nonneg (abs_nonneg (s - t)) (norm2_nonneg a b)
  nlinarith

/-- Canonical ray sections remain inside the original coordinate rectangle. -/
theorem ray_section_in_cube {a b s : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ s * a ∧ s * a ≤ 1 ∧ 0 ≤ s * b ∧ s * b ≤ 1 := by
  have hsa : s * a ≤ a := by nlinarith
  have hsb : s * b ≤ b := by nlinarith
  exact ⟨mul_nonneg hs0 ha0, hsa.trans ha1,
    mul_nonneg hs0 hb0, hsb.trans hb1⟩

def reverseFoldScale (r t : ℝ) : ℝ := (t * (1 + r) - 1) / r

theorem reverse_fold_before {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hcut : t ≤ 1 / (1 + r)) :
    0 ≤ t * (1 + r) ∧ t * (1 + r) ≤ 1 := by
  constructor
  · exact mul_nonneg ht (by linarith)
  · exact (le_div_iff₀ (by linarith : 0 < 1 + r)).1 hcut

theorem reverse_fold_after {r t : ℝ} (hr : 0 < r)
    (hcut : 1 / (1 + r) ≤ t) (ht : t ≤ 1) :
    0 ≤ reverseFoldScale r t ∧ reverseFoldScale r t ≤ 1 ∧
      1 + reverseFoldScale r t * r = t * (1 + r) := by
  have hcross : 1 ≤ t * (1 + r) :=
    (div_le_iff₀ (by linarith : 0 < 1 + r)).1 hcut
  have hr0 : r ≠ 0 := ne_of_gt hr
  unfold reverseFoldScale
  refine ⟨div_nonneg (by linarith) hr.le, ?_, ?_⟩
  · apply (div_le_iff₀ hr).2
    nlinarith
  · field_simp [hr0]
    ring

/-- On the collar part the piecewise inverse fold preserves the exact normal length. -/
theorem reverse_fold_normal_length {r : ℝ} (hr : 0 < r)
    (a b s t : ℝ) (hendpoint : norm2 a b = r) :
    norm2 ((reverseFoldScale r s - reverseFoldScale r t) * a)
      ((reverseFoldScale r s - reverseFoldScale r t) * b) =
      |s - t| * (1 + r) := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hdiff : reverseFoldScale r s - reverseFoldScale r t =
      (s - t) * (1 + r) / r := by
    unfold reverseFoldScale
    field_simp [hr0]
    ring
  rw [radial_section_exact, hdiff, hendpoint, abs_div, abs_mul,
    abs_of_pos hr, abs_of_pos (by linarith : 0 < 1 + r)]
  field_simp [hr0] <;> ring

theorem retained_coordinate_bounds {a t : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ t * a ∧ t * a ≤ 1 := by
  constructor
  · exact mul_nonneg ht0 ha0
  · nlinarith

def radius (x y : ℝ) : List ℝ → ℝ
  | [] => norm2 x y
  | a :: as => norm2 (1 + radius x y as) a

lemma radius_nonneg (x y : ℝ) (ys : List ℝ) : 0 ≤ radius x y ys := by
  cases ys <;> exact norm2_nonneg _ _

lemma radius_pos_of_x_pos {x y : ℝ} (hx : 0 < x) (ys : List ℝ) :
    0 < radius x y ys := by
  cases ys with
  | nil => exact norm2_pos hx
  | cons a as =>
      apply norm2_pos
      linarith [radius_nonneg x y as]

/-- A position in one transverse cube; retained coordinates specify its index. -/
structure CorridorPosition where
  retained : List ℝ
  x : ℝ
  y : ℝ

def CorridorPosition.Valid (p : CorridorPosition) : Prop :=
  (∀ a ∈ p.retained, 0 ≤ a ∧ a ≤ 1) ∧
    0 ≤ p.x ∧ p.x ≤ 1 ∧ 0 ≤ p.y ∧ p.y ≤ 1

/-- Reverse every fold with its actual crossing time, rather than drawing a ray to
the virtual endpoint outside a unit cube. -/
def unfoldedPosition (x y : ℝ) : List ℝ → ℝ → CorridorPosition
  | [], t => ⟨[], t * x, t * y⟩
  | a :: as, t => by
      classical
      exact if t * (1 + radius x y as) ≤ 1 then
        ⟨[], t * (1 + radius x y as), t * a⟩
      else
        let p := unfoldedPosition x y as (reverseFoldScale (radius x y as) t)
        ⟨t * a :: p.retained, p.x, p.y⟩

theorem unfoldedPosition_zero (x y : ℝ) (ys : List ℝ) :
    unfoldedPosition x y ys 0 = ⟨[], 0, 0⟩ := by
  cases ys <;> simp [unfoldedPosition]

theorem unfoldedPosition_one {x y : ℝ} (hx : 0 < x) (ys : List ℝ) :
    unfoldedPosition x y ys 1 = ⟨ys, x, y⟩ := by
  induction ys with
  | nil => simp [unfoldedPosition]
  | cons a as ih =>
      have hr := radius_pos_of_x_pos (y := y) hx as
      have hcut : ¬ (1 : ℝ) + radius x y as ≤ 1 := by linarith
      have hs : reverseFoldScale (radius x y as) 1 = 1 := by
        unfold reverseFoldScale
        field_simp [ne_of_gt hr]
        ring
      simp only [unfoldedPosition, if_neg hcut, hs, ih, one_mul]

/-- The complete recursively reconstructed path stays in actual unit cubes. -/
theorem unfoldedPosition_valid {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (ys : List ℝ)
    (hys : ∀ a ∈ ys, 0 ≤ a ∧ a ≤ 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (unfoldedPosition x y ys t).Valid := by
  induction ys generalizing t with
  | nil =>
      have hx := retained_coordinate_bounds hx0.le hx1 ht0 ht1
      have hy := retained_coordinate_bounds hy0 hy1 ht0 ht1
      exact ⟨fun _ ha => False.elim (List.not_mem_nil ha), hx.1, hx.2, hy.1, hy.2⟩
  | cons a as ih =>
      have ha := hys a (by simp)
      have has : ∀ a ∈ as, 0 ≤ a ∧ a ≤ 1 := by
        intro b hb
        exact hys b (by simp [hb])
      have hr := radius_pos_of_x_pos (y := y) hx0 as
      have hta := retained_coordinate_bounds ha.1 ha.2 ht0 ht1
      by_cases hcut : t * (1 + radius x y as) ≤ 1
      · simp only [unfoldedPosition, if_pos hcut, CorridorPosition.Valid]
        exact ⟨by simp, mul_nonneg ht0 (by linarith), hcut, hta.1, hta.2⟩
      · have hcut' : 1 / (1 + radius x y as) ≤ t := by
          apply (div_le_iff₀ (by linarith : 0 < 1 + radius x y as)).2
          linarith
        have hscale := reverse_fold_after hr hcut' ht1
        have hrec := ih has (reverseFoldScale (radius x y as) t) hscale.1 hscale.2.1
        simp only [unfoldedPosition, if_neg hcut, CorridorPosition.Valid]
        refine ⟨?_, hrec.2⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hta
        · exact hrec.1 b hb

lemma norm2_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    norm2 x y ≤ x + y := by
  have hs := norm2_sq x y
  have hn := norm2_nonneg x y
  nlinarith [mul_nonneg hx hy]

/-- The whole positive graph lies strictly inside the height coordinate of the terminal cube. -/
theorem radius_bound {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) (ys : List ℝ)
    (hys : ∀ a ∈ ys, 0 ≤ a ∧ a < 1) :
    radius x y ys < 2 * ((ys.length : ℝ) + 1) := by
  induction ys with
  | nil =>
      have h := norm2_le_add hx0 hy0
      simp only [radius, List.length_nil, Nat.cast_zero]
      linarith
  | cons a as ih =>
      have ha := hys a (by simp)
      have has : ∀ a ∈ as, 0 ≤ a ∧ a < 1 := by
        intro b hb
        exact hys b (by simp [hb])
      have hrec := ih has
      have h := norm2_le_add
        (show 0 ≤ 1 + radius x y as by linarith [radius_nonneg x y as]) ha.1
      simp only [radius, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

def edgeCost (b c r z u : ℝ) : ℝ := norm2 b (u + c) + norm2 r (z - u)

def crossing (b c r z : ℝ) : ℝ := (b * z - c * r) / (b + r)

lemma edgeCost_lower (b c r z u : ℝ) :
    norm2 (b + r) (z + c) ≤ edgeCost b c r z u := by
  have h := norm2_triangle b (u + c) r (z - u)
  have heq : (u + c) + (z - u) = z + c := by ring
  simpa only [heq, edgeCost] using h

theorem crossing_nonneg_iff {b c r z : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    0 ≤ crossing b c r z ↔ c * r ≤ b * z := by
  unfold crossing
  rw [le_div_iff₀ (by linarith : 0 < b + r)]
  constructor <;> intro h <;> nlinarith

theorem crossing_le_height {b c r z : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    crossing b c r z ≤ z := by
  unfold crossing
  apply (div_le_iff₀ (by linarith : 0 < b + r)).2
  nlinarith [mul_nonneg hc hr, mul_nonneg hr hz]

theorem edgeCost_at_crossing {b c r z : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    edgeCost b c r z (crossing b c r z) = norm2 (b + r) (z + c) := by
  have hbr : 0 < b + r := by linarith
  have hbr0 : b + r ≠ 0 := ne_of_gt hbr
  have hfirst : crossing b c r z + c = (b / (b + r)) * (z + c) := by
    unfold crossing
    field_simp [hbr0]
    ring
  have hsecond : z - crossing b c r z = (r / (b + r)) * (z + c) := by
    unfold crossing
    field_simp [hbr0]
    ring
  have hbscale : b = (b / (b + r)) * (b + r) := by field_simp [hbr0]
  have hrscale : r = (r / (b + r)) * (b + r) := by field_simp [hbr0]
  unfold edgeCost
  rw [hfirst, hsecond]
  conv_lhs =>
    arg 1
    arg 1
    rw [hbscale]
  conv_lhs =>
    arg 2
    arg 1
    rw [hrscale]
  rw [norm2_scale (div_nonneg hb.le hbr.le), norm2_scale (div_nonneg hr hbr.le)]
  field_simp [hbr0]

/-- When the unconstrained crossing lies below the shared edge, its lower endpoint minimizes. -/
theorem edgeCost_min_at_zero {b c r z : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (hr : 0 < r) (hz : 0 ≤ z)
    (hside : b * z ≤ c * r) (u : ℝ) (hu : 0 ≤ u) :
    edgeCost b c r z 0 ≤ edgeCost b c r z u := by
  let a := norm2 b c
  let d := norm2 r z
  have ha : 0 < a := norm2_pos hb
  have hd : 0 < d := norm2_pos hr
  have ha2 : a ^ 2 = b ^ 2 + c ^ 2 := norm2_sq b c
  have hd2 : d ^ 2 = r ^ 2 + z ^ 2 := norm2_sq r z
  have hprod : (c * d) ^ 2 - (z * a) ^ 2 = (c * r) ^ 2 - (b * z) ^ 2 := by
    rw [mul_pow, mul_pow, hd2, ha2]
    ring
  have hangle : z * a ≤ c * d := by
    have hbz := mul_nonneg hb.le hz
    have hcr := mul_nonneg hc hr.le
    have hcd := mul_nonneg hc hd.le
    have hza := mul_nonneg hz ha.le
    have hs : (b * z) ^ 2 ≤ (c * r) ^ 2 := (sq_le_sq₀ hbz hcr).2 hside
    nlinarith
  have hfirst : a * (norm2 b (u + c) - a) ≥ c * u := by
    have h := dot_le_norm2 b c b (u + c)
    change _ ≤ a * _ at h
    nlinarith
  have hsecond : d * (norm2 r (z - u) - d) ≥ -(z * u) := by
    have h := dot_le_norm2 r z r (z - u)
    change _ ≤ d * _ at h
    nlinarith
  have hf := mul_le_mul_of_nonneg_left hfirst hd.le
  have hs := mul_le_mul_of_nonneg_left hsecond ha.le
  have hdiff := mul_nonneg hu (sub_nonneg.mpr hangle)
  have hab : 0 < a * d := mul_pos ha hd
  have hsum : 0 ≤ norm2 b (u + c) + norm2 r (z - u) - (a + d) := by
    nlinarith
  simp only [edgeCost, zero_add, sub_zero]
  change a + d ≤ _
  linarith

end VistalDegree
end
