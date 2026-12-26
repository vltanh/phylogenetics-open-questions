import ProjectedMeans.Defs

namespace ProjectedMeans

lemma minTwice_swap₁₂ {p q r : ℝ} (h : minTwice p q r) : minTwice q p r := by
  rcases h with ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨h, hp⟩
  · exact Or.inl ⟨h.symm, h ▸ hp⟩
  · exact Or.inr (Or.inr ⟨h, hp⟩)
  · exact Or.inr (Or.inl ⟨h, hp⟩)

lemma minTwice_swap₁₃ {p q r : ℝ} (h : minTwice p q r) : minTwice r q p := by
  rcases h with ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨h, hp⟩
  · exact Or.inr (Or.inr ⟨h.symm, h ▸ hp⟩)
  · exact Or.inr (Or.inl ⟨h.symm, h ▸ hp⟩)
  · exact Or.inl ⟨h.symm, h ▸ hp⟩

theorem flip₁_wald {q : Quad} (h : WaldQuad q) : WaldQuad (flip₁ q) := by
  rcases h with ⟨hb, ht, hf⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [bounds, flip₁, and_assoc, and_left_comm, and_comm] using hb
  · rcases ht with ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅, h₆⟩,
      ⟨h₇, h₈, h₉⟩, ⟨h₁₀, h₁₁, h₁₂⟩⟩
    dsimp [triangles, triple, flip₁]
    (repeat' apply And.intro) <;> nlinarith
  · simpa only [fourPoint, flip₁, mul_comm] using hf

theorem flip₂_wald {q : Quad} (h : WaldQuad q) : WaldQuad (flip₂ q) := by
  rcases h with ⟨hb, ht, hf⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [bounds, flip₂, and_assoc, and_left_comm, and_comm] using hb
  · rcases ht with ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅, h₆⟩,
      ⟨h₇, h₈, h₉⟩, ⟨h₁₀, h₁₁, h₁₂⟩⟩
    dsimp [triangles, triple, flip₂]
    (repeat' apply And.intro) <;> nlinarith
  · simpa only [fourPoint, flip₂, mul_comm] using hf

theorem exchange_wald {q : Quad} (h : WaldQuad q) : WaldQuad (exchange q) := by
  rcases h with ⟨hb, ht, hf⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [bounds, exchange, and_assoc, and_left_comm, and_comm] using hb
  · rcases ht with ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅, h₆⟩,
      ⟨h₇, h₈, h₉⟩, ⟨h₁₀, h₁₁, h₁₂⟩⟩
    dsimp [triangles, triple, exchange]
    (repeat' apply And.intro) <;> nlinarith
  · exact minTwice_swap₁₂ hf

theorem rotate_wald {q : Quad} (h : WaldQuad q) : WaldQuad (rotate q) := by
  rcases h with ⟨hb, ht, hf⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [bounds, rotate, and_assoc, and_left_comm, and_comm] using hb
  · rcases ht with ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅, h₆⟩,
      ⟨h₇, h₈, h₉⟩, ⟨h₁₀, h₁₁, h₁₂⟩⟩
    dsimp [triangles, triple, rotate]
    (repeat' apply And.intro) <;> nlinarith
  · exact minTwice_swap₁₃ hf

/-- The sample stabilizer fixes precisely the patterns (x,x,z). -/
theorem fixed_form {q : Quad} (h₁ : flip₁ q = q) (h₂ : flip₂ q = q)
    (he : exchange q = q) : q = pattern q.ab q.ab q.ad := by
  have h_ac : q.ac = q.ab := congrArg Quad.ab he
  have h_bd : q.bd = q.ac := congrArg Quad.ac h₁
  have h_bc : q.bc = q.ad := congrArg Quad.ad h₁
  have h_cd : q.cd = q.ab := congrArg Quad.ab h₂
  ext <;> simp [pattern, h_ac, h_bd, h_bc, h_cd]

/-- The fixed forest patterns lie on the opposite quartet branch or the star. -/
theorem fixed_pattern_bounds {x z : ℝ} (h : WaldQuad (pattern x x z)) :
    0 ≤ x ∧ x ≤ z ∧ z < 1 := by
  have hx : 0 ≤ x := h.1.1
  have hz : 0 ≤ z := h.1.2.2.2.2.1
  have hz₁ : z < 1 := h.1.2.2.2.2.2.1
  have hf : minTwice (x * x) (x * x) (z * z) := h.2.2
  have hsq : x * x ≤ z * z := by
    rcases hf with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact h.le
    · exact h.le
  have hxz : x ≤ z := by
    by_contra hn
    have hzx : z < x := lt_of_not_ge hn
    have hp : 0 < (x - z) * (x + z) :=
      mul_pos (sub_pos.mpr hzx) (by linarith)
    nlinarith
  exact ⟨hx, hxz, hz₁⟩

/-- Equal pendant correlations realize this entire closed quartet branch. -/
theorem pattern_wald {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x < 1) :
    WaldQuad (pattern x y y) := by
  have hx₀ : 0 ≤ x := le_trans hy hyx
  have hy₁ : y < 1 := lt_of_le_of_lt hyx hx
  have hyy : y * y ≤ x := by
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hy₁.le)]
  have hxy : x * y ≤ y := by
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hx.le)]
  have hs : y * y ≤ x * x := by
    have hp := mul_nonneg (sub_nonneg.mpr hyx) (add_nonneg hx₀ hy)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp [bounds, pattern]
    exact ⟨hx₀, hx, hy, hy₁, hy, hy₁, hy, hy₁, hy, hy₁, hx₀, hx⟩
  · dsimp [triangles, triple, pattern]
    (repeat' apply And.intro) <;> nlinarith
  · exact Or.inr (Or.inr ⟨rfl, hs⟩)

theorem star_wald {t : ℝ} (ht : 0 ≤ t) (ht₁ : t < 1) :
    WaldQuad (pattern t t t) := pattern_wald ht le_rfl ht₁

theorem split_wald {t e : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e) (hte : t + e < 1) :
    WaldQuad (pattern (t + e) t t) := pattern_wald ht (by linarith) hte

theorem equal_pendants (p s : ℝ) :
    quartetMap p p p p s = pattern (p * p) (p * p * s) (p * p * s) := by
  ext <;> dsimp [quartetMap, pattern] <;> ring

theorem positive_edge_parameters {p s : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (hs₁ : s < 1) :
    0 < p * p * s ∧ p * p * s < p * p ∧ p * p < 1 := by
  have hp₂ : 0 < p * p := mul_pos hp hp
  refine ⟨mul_pos hp₂ hs, ?_, ?_⟩
  · nlinarith [mul_pos hp₂ (sub_pos.mpr hs₁)]
  · nlinarith [mul_pos (sub_pos.mpr hp₁) (show 0 < 1 + p by linarith)]

theorem sample_exchange (a b : ℝ) :
    exchange (pattern a b b) = pattern b a b := by rfl

end ProjectedMeans
