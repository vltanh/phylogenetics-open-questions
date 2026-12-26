module

public import SharedSelection.Algebra

public section

namespace SharedSelection

private theorem uniform_lower {α : Type} (s : Finset α) (b : α → ℝ)
    (positive : ∀ x ∈ s, 0 < b x) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ∀ x ∈ s, ε ≤ b x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, le_rfl, by simp⟩
  | insert x s hx ih =>
    obtain ⟨ε, hε, h₁, hb⟩ := ih (fun y hy => positive y (Finset.mem_insert_of_mem hy))
    refine ⟨min ε (b x), lt_min hε (positive _ (Finset.mem_insert_self _ _)),
      (min_le_left _ _).trans h₁, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hb y hy)

theorem covariance_feasibility {n r : ℕ} (T : RootedTopology n)
    (V : Exposure n r) (S : Covariance n) :
    (∃ b variance, admissible T b variance ∧ covariance T b V variance = S) ↔
      ∃ b variance h ε, 0 < ε ∧ ε ≤ 1 ∧ commonHeight T b h ∧
        (∀ C ∈ T.clades, ε ≤ b C) ∧ (∀ g, 0 ≤ variance g) ∧ covariance T b V variance = S := by
  constructor
  · rintro ⟨b, variance, ⟨⟨h, hc⟩, hb, hl⟩, he⟩
    obtain ⟨ε, hε, h₁, hlower⟩ := uniform_lower T.clades b hb
    exact ⟨b, variance, h, ε, hε, h₁, hc, hlower, hl, he⟩
  · rintro ⟨b, variance, h, ε, hε, _, hc, hb, hl, he⟩
    exact ⟨b, variance, ⟨⟨h, hc⟩, fun C hC => hε.trans_le (hb C hC), hl⟩, he⟩

private theorem clock_scale {n : ℕ} (T : RootedTopology n) (b : Lengths n)
    (h : isClock T b) (factor : ℝ) :
    isClock T (fun C => factor * b C) := by
  obtain ⟨height, h⟩ := h
  refine ⟨factor * height, fun i => ?_⟩
  have hi := h i
  unfold brownian at hi ⊢
  rw [← hi, Finset.mul_sum]
  simp only [mul_assoc]

theorem collision_feasibility {n r : ℕ} (T U : RootedTopology n)
    (V : Exposure n r) :
    (∃ b b' variance variance', admissible T b variance ∧ admissible U b' variance' ∧
      covariance T b V variance = covariance U b' V variance') ↔
    (∃ b b' variance variance', isClock T b ∧ isClock U b' ∧
      (∀ C ∈ T.clades, 1 ≤ b C) ∧ (∀ C ∈ U.clades, 1 ≤ b' C) ∧
      (∀ g, 0 ≤ variance g) ∧ (∀ g, 0 ≤ variance' g) ∧
      covariance T b V variance = covariance U b' V variance') := by
  constructor
  · rintro ⟨b, b', variance, variance', ⟨hc, hb, hvariance⟩, ⟨hc', hb', hvariance'⟩, he⟩
    obtain ⟨ε, hε, _, hlo⟩ := uniform_lower T.clades b hb
    obtain ⟨δ, hδ, _, hlo'⟩ := uniform_lower U.clades b' hb'
    let d := min ε δ
    have hd : 0 < d := lt_min hε hδ
    have hinv : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
    have scale (x : ℝ) (hx : d ≤ x) : 1 ≤ d⁻¹ * x := by
      rw [inv_mul_eq_div]
      exact (one_le_div hd).mpr hx
    refine ⟨(fun C => d⁻¹ * b C), (fun C => d⁻¹ * b' C),
      (fun g => d⁻¹ * variance g), (fun g => d⁻¹ * variance' g),
      clock_scale T b hc _, clock_scale U b' hc' _,
      (fun C hC => scale _ ((min_le_left _ _).trans (hlo C hC))),
      (fun C hC => scale _ ((min_le_right _ _).trans (hlo' C hC))),
      (fun g => mul_nonneg hinv (hvariance g)), (fun g => mul_nonneg hinv (hvariance' g)), ?_⟩
    funext i j
    rw [covariance_scale, covariance_scale, he]
  · rintro ⟨b, b', variance, variance', hc, hc', hb, hb', hvariance, hvariance', he⟩
    exact ⟨b, b', variance, variance', ⟨hc, fun C hC => zero_lt_one.trans_le (hb C hC), hvariance⟩,
      ⟨hc', fun C hC => zero_lt_one.trans_le (hb' C hC), hvariance'⟩, he⟩

end SharedSelection
