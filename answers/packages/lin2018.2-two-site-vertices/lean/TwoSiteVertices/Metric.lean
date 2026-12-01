import TwoSiteVertices.Defs

namespace TwoSiteVertices

variable {E : Type*} [Fintype E] [Nonempty E]

theorem coordinate_difference_le (u v : E → ℝ) (i j : E) :
    (u i - v i) - (u j - v j) ≤ tropicalDistance u v := by
  exact Finset.le_sup' (fun q : E × E => (u q.1 - v q.1) - (u q.2 - v q.2))
    (Finset.mem_univ (i, j))

theorem distance_le_iff (u v : E → ℝ) (r : ℝ) :
    tropicalDistance u v ≤ r ↔
      ∀ i j, (u i - v i) - (u j - v j) ≤ r := by
  simp [tropicalDistance, Finset.sup'_le_iff]

theorem distance_nonneg (u v : E → ℝ) : 0 ≤ tropicalDistance u v := by
  obtain ⟨i⟩ := ‹Nonempty E›
  simpa using coordinate_difference_le u v i i

@[simp] theorem distance_self (u : E → ℝ) : tropicalDistance u u = 0 := by
  apply le_antisymm _ (distance_nonneg _ _)
  simp [distance_le_iff]

theorem distance_symm (u v : E → ℝ) : tropicalDistance u v = tropicalDistance v u := by
  apply le_antisymm
  · apply (distance_le_iff _ _ _).2
    intro i j
    have h := coordinate_difference_le v u j i
    linarith
  · apply (distance_le_iff _ _ _).2
    intro i j
    have h := coordinate_difference_le u v j i
    linarith

theorem distance_triangle (u v w : E → ℝ) :
    tropicalDistance u w ≤ tropicalDistance u v + tropicalDistance v w := by
  apply (distance_le_iff _ _ _).2
  intro i j
  have h₁ := coordinate_difference_le u v i j
  have h₂ := coordinate_difference_le v w i j
  linarith

theorem distance_translate (u v w : E → ℝ) :
    tropicalDistance (fun i => u i + w i) (fun i => v i + w i) =
      tropicalDistance u v := by
  apply le_antisymm
  · apply (distance_le_iff _ _ _).2
    intro i j
    simpa only [add_sub_add_right_eq_sub] using coordinate_difference_le u v i j
  · apply (distance_le_iff _ _ _).2
    intro i j
    simpa only [add_sub_add_right_eq_sub] using
      coordinate_difference_le (fun i => u i + w i) (fun i => v i + w i) i j

theorem two_site_iff_metric_interval (u v x : E → ℝ) :
    twoSiteFW u v x ↔
      tropicalDistance x u + tropicalDistance x v = tropicalDistance u v := by
  have hlower (y : E → ℝ) : tropicalDistance u v ≤
      tropicalDistance y u + tropicalDistance y v := by
    simpa only [distance_symm u y] using distance_triangle u y v
  constructor
  · intro h
    have hz := h u
    simpa using le_antisymm (by simpa using hz) (hlower x)
  · intro h y
    rw [h]
    exact hlower y

/-- The full coordinate reduction. Repeated minimum and maximum coordinates
are allowed; they are forced to 0 and t respectively by these inequalities. -/
theorem two_site_box_iff (p x : E → ℝ) (a b : E) (L : ℝ)
    (ha : p a = 0) (hb : p b = L)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ L) (hx : x a = 0) :
    twoSiteFW (fun _ => 0) p x ↔
      0 ≤ x b ∧ x b ≤ L ∧
        ∀ i, lower L (p i) (x b) ≤ x i ∧ x i ≤ upper (p i) (x b) := by
  have hd : tropicalDistance (fun _ : E => 0) p = L := by
    apply le_antisymm
    · apply (distance_le_iff _ _ _).2
      intro i j
      have hi := hp i
      have hj := hp j
      linarith
    · have h := coordinate_difference_le (fun _ : E => 0) p a b
      simpa [ha, hb] using h
  rw [two_site_iff_metric_interval, hd]
  have h₁ := coordinate_difference_le x (fun _ : E => 0) b a
  have h₂ := coordinate_difference_le x p a b
  simp only [sub_zero, hx, ha, hb, zero_sub] at h₁ h₂
  constructor
  · intro h
    have hd₁ : tropicalDistance x (fun _ : E => 0) = x b := by linarith
    have hd₂ : tropicalDistance x p = L - x b := by linarith
    refine ⟨?_, ?_, ?_⟩
    · linarith [distance_nonneg x (fun _ : E => 0)]
    · linarith [distance_nonneg x p]
    · intro i
      have ha₁ := coordinate_difference_le x (fun _ : E => 0) i a
      have ha₂ := coordinate_difference_le x (fun _ : E => 0) b i
      have hb₁ := coordinate_difference_le x p a i
      have hb₂ := coordinate_difference_le x p i b
      simp only [sub_zero, hx, ha, hb, hd₁, hd₂] at ha₁ ha₂ hb₁ hb₂
      simp only [lower, upper, max_le_iff, le_min_iff]
      constructor <;> constructor <;> linarith
  · rintro ⟨ht₀, htL, hbox⟩
    have bounds (i : E) :
        0 ≤ x i ∧ x i ≤ x b ∧ x b - L + p i ≤ x i ∧ x i ≤ p i := by
      have hi := hbox i
      simp only [lower, upper, max_le_iff, le_min_iff] at hi
      tauto
    have hd₁ : tropicalDistance x (fun _ : E => 0) ≤ x b := by
      apply (distance_le_iff _ _ _).2
      intro i j
      have hi := bounds i
      have hj := bounds j
      simp only [sub_zero]
      linarith
    have hd₂ : tropicalDistance x p ≤ L - x b := by
      apply (distance_le_iff _ _ _).2
      intro i j
      have hi := bounds i
      have hj := bounds j
      linarith
    linarith

end TwoSiteVertices
