import TwoSiteVertices.Metric
import TwoSiteVertices.Caterpillars

namespace TwoSiteVertices

variable {E : Type*} [Fintype E] [Nonempty E]

theorem metric_interval_extension (u v U V x : E → ℝ)
    (he : tropicalDistance U u + tropicalDistance u v + tropicalDistance v V =
      tropicalDistance U V) (hx : twoSiteFW u v x) : twoSiteFW U V x := by
  rw [two_site_iff_metric_interval] at hx ⊢
  have h₁ := distance_triangle x u U
  have h₂ := distance_triangle x v V
  have h₃ := distance_triangle U x V
  rw [distance_symm u U] at h₁
  rw [distance_symm U x] at h₃
  linarith

/-- A family of outer pairs containing one central pair has exactly the
central pair's median set. No duplication assumption is used. -/
theorem paired_fw_iff {J : Type*} [Fintype J] (U V : J → E → ℝ)
    (j₀ : J) (he : ∀ j, tropicalDistance (U j) (U j₀) +
      tropicalDistance (U j₀) (V j₀) + tropicalDistance (V j₀) (V j) =
      tropicalDistance (U j) (V j)) (x : E → ℝ) :
    pairedFW U V x ↔ twoSiteFW (U j₀) (V j₀) x := by
  have lower (y : E → ℝ) (j : J) : tropicalDistance (U j) (V j) ≤
      tropicalDistance y (U j) + tropicalDistance y (V j) := by
    simpa only [distance_symm (U j) y] using distance_triangle (U j) y (V j)
  have central : twoSiteFW (U j₀) (V j₀) (U j₀) := by
    rw [two_site_iff_metric_interval]
    simp
  have attained : (∑ j, (tropicalDistance (U j₀) (U j) +
      tropicalDistance (U j₀) (V j))) = ∑ j, tropicalDistance (U j) (V j) := by
    apply Finset.sum_congr rfl
    intro j _
    exact (two_site_iff_metric_interval _ _ _).mp
      (metric_interval_extension _ _ _ _ _ (he j) central)
  constructor
  · intro hx
    have hupper := hx (U j₀)
    rw [attained] at hupper
    have htotal : (∑ j, tropicalDistance (U j) (V j)) =
        ∑ j, (tropicalDistance x (U j) + tropicalDistance x (V j)) :=
      le_antisymm (Finset.sum_le_sum (fun j _ => lower x j)) hupper
    have hj₀ := (Finset.sum_eq_sum_iff_of_le (fun j _ => lower x j)).mp htotal j₀
      (Finset.mem_univ j₀)
    exact (two_site_iff_metric_interval _ _ _).mpr hj₀.symm
  · intro hx y
    have hall (j : J) := (two_site_iff_metric_interval _ _ _).mp
      (metric_interval_extension _ _ _ _ _ (he j) hx)
    calc
      (∑ j, (tropicalDistance x (U j) + tropicalDistance x (V j))) =
          ∑ j, tropicalDistance (U j) (V j) := Finset.sum_congr rfl (fun j _ => hall j)
      _ ≤ ∑ j, (tropicalDistance y (U j) + tropicalDistance y (V j)) :=
        Finset.sum_le_sum (fun j _ => lower y j)

lemma distance_extreme_difference (u v : E → ℝ) (a b : E)
    (h : ∀ i, u a - v a ≤ u i - v i ∧ u i - v i ≤ u b - v b) :
    tropicalDistance u v = (u b - v b) - (u a - v a) := by
  apply le_antisymm
  · apply (distance_le_iff _ _ _).2
    intro i j
    have hi := h i
    have hj := h j
    linarith
  · exact coordinate_difference_le u v b a

theorem opposite_scaled_distance (u v : E → ℝ) (a b : E)
    (hu : ∀ i, u b ≤ u i ∧ u i ≤ u a)
    (hv : ∀ i, v a ≤ v i ∧ v i ≤ v b)
    (l m : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m) :
    tropicalDistance (fun i => l * u i) (fun i => m * v i) =
      l * (u a - u b) + m * (v b - v a) := by
  have h := distance_extreme_difference (fun i => l * u i) (fun i => m * v i) b a
    (fun i => ⟨sub_le_sub (mul_le_mul_of_nonneg_left (hu i).1 hl)
      (mul_le_mul_of_nonneg_left (hv i).2 hm),
      sub_le_sub (mul_le_mul_of_nonneg_left (hu i).2 hl)
        (mul_le_mul_of_nonneg_left (hv i).1 hm)⟩)
  rw [h]
  ring

lemma self_scaled_distance (u : E → ℝ) (a b : E)
    (hu : ∀ i, u b ≤ u i ∧ u i ≤ u a) (l : ℝ) (hl : 1 ≤ l) :
    tropicalDistance (fun i => l * u i) u = (l - 1) * (u a - u b) := by
  have h := distance_extreme_difference (fun i => l * u i) u b a (fun i => by
    have h₁ := mul_le_mul_of_nonneg_left (hu i).1 (show 0 ≤ l - 1 by linarith)
    have h₂ := mul_le_mul_of_nonneg_left (hu i).2 (show 0 ≤ l - 1 by linarith)
    constructor <;> nlinarith)
  rw [h]
  ring

theorem opposite_scaled_extension (u v : E → ℝ) (a b : E)
    (hu : ∀ i, u b ≤ u i ∧ u i ≤ u a)
    (hv : ∀ i, v a ≤ v i ∧ v i ≤ v b)
    (l m : ℝ) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    tropicalDistance (fun i => l * u i) u + tropicalDistance u v +
      tropicalDistance v (fun i => m * v i) =
      tropicalDistance (fun i => l * u i) (fun i => m * v i) := by
  have h₁ := self_scaled_distance u a b hu l hl
  have h₂ := opposite_scaled_distance u v a b hu hv 1 1 (by norm_num) (by norm_num)
  simp only [one_mul] at h₂
  have h₃ := self_scaled_distance v b a hv m hm
  rw [distance_symm (fun i => m * v i) v] at h₃
  have h₄ := opposite_scaled_distance u v a b hu hv l m (by linarith) (by linarith)
  rw [h₁, h₂, h₃, h₄]
  ring

theorem opposite_scaled_samples {J : Type*} [Fintype J]
    (u v : E → ℝ) (a b : E)
    (hu : ∀ i, u b ≤ u i ∧ u i ≤ u a)
    (hv : ∀ i, v a ≤ v i ∧ v i ≤ v b)
    (l m : J → ℝ) (hl : ∀ j, 1 ≤ l j) (hm : ∀ j, 1 ≤ m j)
    (j₀ : J) (hl₀ : l j₀ = 1) (hm₀ : m j₀ = 1) (x : E → ℝ) :
    pairedFW (fun j i => l j * u i) (fun j i => m j * v i) x ↔ twoSiteFW u v x := by
  have h := paired_fw_iff (fun j i => l j * u i) (fun j i => m j * v i) j₀
    (fun j => by
      simp only [hl₀, hm₀, one_mul]
      exact opposite_scaled_extension u v a b hu hv (l j) (m j) (hl j) (hm j)) x
  simpa only [hl₀, hm₀, one_mul] using h

theorem positive_scales_projectively_equal_iff (u : E → ℝ) (a b : E)
    (hu : u a ≠ u b) (l m : ℝ) :
    ProjectivelyEqual (fun i => l * u i) (fun i => m * u i) ↔ l = m := by
  constructor
  · rintro ⟨c, hc⟩
    have ha := hc a
    have hb := hc b
    have he : (l - m) * (u a - u b) = 0 := by nlinarith
    rcases mul_eq_zero.mp he with h | h
    · linarith
    · exact False.elim (hu (by linarith))
  · rintro rfl
    exact ⟨0, fun _ => by ring⟩

theorem opposite_positive_scales_distinct (u v : E → ℝ) (a b : E)
    (hu : u b < u a) (hv : v a < v b) (l m : ℝ) (hl : 0 < l) (hm : 0 < m) :
    ¬ProjectivelyEqual (fun i => l * u i) (fun i => m * v i) := by
  rintro ⟨c, hc⟩
  have ha := hc a
  have hb := hc b
  have h₁ := mul_lt_mul_of_pos_left hu hl
  have h₂ := mul_lt_mul_of_pos_left hv hm
  linarith

theorem caterpillar_opposite_bounds (n : ℕ) (hn : 3 ≤ n) :
    (∀ e, forwardTree n (firstEdge n hn) ≤ forwardTree n e ∧
      forwardTree n e ≤ forwardTree n (lastEdge n hn)) ∧
    (∀ e, reverseTree n (lastEdge n hn) ≤ reverseTree n e ∧
      reverseTree n e ≤ reverseTree n (firstEdge n hn)) := by
  have hexp : n - 1 - (n - 2) = 1 := by omega
  constructor
  · intro e
    obtain ⟨_, hj₀, hj₁⟩ := edge_indices e
    have hlo := pow_le_pow_right₀ (by norm_num : 1 ≤ (5 : ℕ)) hj₀
    have hhi := pow_le_pow_right₀ (by norm_num : 1 ≤ (5 : ℕ)) hj₁
    constructor
    · simp only [forwardTree, firstEdge]
      exact_mod_cast hlo
    · simp only [forwardTree, lastEdge]
      exact_mod_cast hhi
  · intro e
    obtain ⟨hi, _, _⟩ := edge_indices e
    have hlo := Nat.mul_le_mul_left (heightScale n)
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (5 : ℕ))
        (show 1 ≤ n - 1 - e.1.1.val by omega))
    have hhi := Nat.mul_le_mul_left (heightScale n)
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (5 : ℕ))
        (show n - 1 - e.1.1.val ≤ n - 1 from Nat.sub_le _ _))
    constructor
    · simp only [reverseTree, lastEdge, hexp]
      exact_mod_cast hlo
    · simp only [reverseTree, firstEdge, Nat.sub_zero]
      exact_mod_cast hhi

theorem caterpillar_strict_extrema (n : ℕ) (hn : 3 ≤ n) :
    forwardTree n (firstEdge n hn) < forwardTree n (lastEdge n hn) ∧
      reverseTree n (lastEdge n hn) < reverseTree n (firstEdge n hn) := by
  have hp := pow_right_strictMono₀ (by norm_num : 1 < (5 : ℕ))
    (show 1 < n - 1 by omega)
  have hexp : n - 1 - (n - 2) = 1 := by omega
  constructor
  · simp only [forwardTree, firstEdge, lastEdge]
    exact_mod_cast hp
  · have hmul := Nat.mul_lt_mul_of_pos_left hp (height_scale_pos n)
    simp only [reverseTree, firstEdge, lastEdge, Nat.sub_zero, hexp]
    exact_mod_cast hmul

/-- The same sharp polytope for any even number of observations: the
coefficients may be distinct, with one coefficient 1 in each group. -/
theorem caterpillar_even_fw_iff (n : ℕ) (hn : 3 ≤ n) [Nonempty (Edge n)]
    {J : Type*} [Fintype J] (l m : J → ℝ)
    (hl : ∀ j, 1 ≤ l j) (hm : ∀ j, 1 ≤ m j)
    (j₀ : J) (hl₀ : l j₀ = 1) (hm₀ : m j₀ = 1) (x : Edge n → ℝ) :
    pairedFW (fun j e => l j * forwardTree n e)
      (fun j e => m j * reverseTree n e) x ↔
      twoSiteFW (forwardTree n) (reverseTree n) x := by
  obtain ⟨hu, hv⟩ := caterpillar_opposite_bounds n hn
  exact opposite_scaled_samples _ _ (lastEdge n hn) (firstEdge n hn)
    hu hv l m hl hm j₀ hl₀ hm₀ x

theorem scaled_caterpillar_inputs (n : ℕ) (l m : ℝ) (hl : 0 < l) (hm : 0 < m) :
    IsForwardCaterpillar n (fun e => l * forwardTree n e) ∧
      IsReverseCaterpillar n (fun e => m * reverseTree n e) := by
  obtain ⟨hu, hv⟩ := caterpillar_inputs n
  constructor
  · refine ⟨fun e => mul_pos hl (hu.1 e), ?_⟩
    intro i j k hij hjk
    obtain ⟨hlt, he⟩ := hu.2 i j k hij hjk
    exact ⟨mul_lt_mul_of_pos_left hlt hl, congrArg (fun z => l * z) he⟩
  · refine ⟨fun e => mul_pos hm (hv.1 e), ?_⟩
    intro i j k hij hjk
    obtain ⟨hlt, he⟩ := hv.2 i j k hij hjk
    exact ⟨mul_lt_mul_of_pos_left hlt hm, congrArg (fun z => m * z) he⟩

theorem caterpillar_samples_distinct (n : ℕ) (hn : 3 ≤ n) [Nonempty (Edge n)]
    {J : Type*} (l m : J → ℝ)
    (hl : ∀ j, 0 < l j) (hm : ∀ j, 0 < m j)
    (hli : Function.Injective l) (hmi : Function.Injective m) :
    (∀ i j, i ≠ j → ¬ProjectivelyEqual
      (fun e => l i * forwardTree n e) (fun e => l j * forwardTree n e)) ∧
    (∀ i j, i ≠ j → ¬ProjectivelyEqual
      (fun e => m i * reverseTree n e) (fun e => m j * reverseTree n e)) ∧
    (∀ i j, ¬ProjectivelyEqual
      (fun e => l i * forwardTree n e) (fun e => m j * reverseTree n e)) := by
  obtain ⟨hu, hv⟩ := caterpillar_strict_extrema n hn
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij he
    have hc := (positive_scales_projectively_equal_iff (forwardTree n)
      (firstEdge n hn) (lastEdge n hn) (ne_of_lt hu) (l i) (l j)).mp he
    exact hij (hli hc)
  · intro i j hij he
    have hc := (positive_scales_projectively_equal_iff (reverseTree n)
      (lastEdge n hn) (firstEdge n hn) (ne_of_lt hv) (m i) (m j)).mp he
    exact hij (hmi hc)
  · intro i j
    exact opposite_positive_scales_distinct _ _ (lastEdge n hn) (firstEdge n hn)
      hu hv (l i) (m j) (hl i) (hm j)

end TwoSiteVertices
