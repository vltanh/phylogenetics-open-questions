import GammaTopology.Convex

namespace GammaTopology

/-- The common-quartet forbidden five-leaf pair. -/
theorem no_typeB {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    (hm : StrictMonoOn f (Set.Ici 0)) (p q : Quintet) : ¬ Matches f p q permB := by
  intro h
  have h01 := h 0 1 (by decide)
  have h03 := h 0 3 (by decide)
  have h04 := h 0 4 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h14 := h 1 4 (by decide)
  have h23 := h 2 3 (by decide)
  have h24 := h 2 4 (by decide)
  simp [Quintet.dist, permB] at h01 h03 h04 h12 h13 h14 h23 h24
  have common : f (p.a + p.x + p.y + p.d) + f (p.c + p.y + p.e) =
      f (p.a + p.x + p.y + p.e) + f (p.c + p.y + p.d) := by linarith
  have changed : f (p.a + p.x + p.y + p.d) + f (p.b + p.x + p.y + p.e) <
      f (p.a + p.x + p.y + p.e) + f (p.b + p.x + p.y + p.d) := by
    linarith [q.hy]
  have across : f (p.a + p.b) + f (p.c + p.y + p.d) =
      f (p.a + p.x + p.y + p.d) + f (p.b + p.x + p.c) := by linarith
  have hz := (rectangle_eq_iff hf (show 0 < p.a + p.x from add_pos p.ha p.hx)
    p.hc (add_pos p.hy p.hd) (add_pos p.hy p.he)).mp
    (by simpa only [add_assoc] using common)
  rcases hz with hac | hde
  · have hd : p.c + p.y + p.d = p.a + p.x + p.y + p.d := by linarith
    rw [hd] at across
    have mono := hm (show p.a + p.b ∈ Set.Ici (0 : ℝ) by
      exact (add_pos p.ha p.hb).le)
      (show p.b + p.x + p.c ∈ Set.Ici (0 : ℝ) by
        exact (add_pos (add_pos p.hb p.hx) p.hc).le)
      (show p.a + p.b < p.b + p.x + p.c by linarith [p.hx])
    linarith
  · have de : p.d = p.e := by linarith
    rw [de] at changed
    linarith

/-- Oriented form of the all-quartets-changed obstruction; useful independently of tree coding. -/
theorem oriented_obstruction {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    (hm : StrictMonoOn f (Set.Ici 0))
    {a b c d e x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y)
    (hab : a < b) (hed : e < d)
    (h₂ : f (a + x + c) + f (b + x + y + e) <
      f (a + x + y + e) + f (b + x + c))
    (h₃ : f (b + x + y + e) + f (c + y + d) <
      f (b + x + y + d) + f (c + y + e))
    (h₄ : f (a + x + y + d) + f (c + y + e) <
      f (a + x + y + e) + f (c + y + d))
    (heq : f (a + b) + f (c + y + e) =
      f (a + x + y + e) + f (b + x + c)) : False := by
  have z₂ := (rectangle_reverse_iff hf (add_pos ha hx) (add_pos hb hx)
    hc (add_pos hy he)).mp (by simpa only [add_assoc] using h₂)
  have hlow : y + e < c := by rcases z₂ with h | h <;> linarith [h.1, h.2]
  have z₃ := (rectangle_reverse_iff hf (add_pos hb hx) hc
    (add_pos hy he) (add_pos hy hd)).mp (by simpa only [add_assoc] using h₃)
  have hupp : c < b + x := by rcases z₃ with h | h <;> linarith [h.1, h.2]
  have z₄ := (rectangle_reverse_iff hf (add_pos ha hx) hc
    (add_pos hy hd) (add_pos hy he)).mp (by simpa only [add_assoc] using h₄)
  have hlow₂ : a + x < c := by rcases z₄ with h | h <;> linarith [h.1, h.2]
  have major := weak_majorization hf hm (add_pos ha hb)
    (add_pos (add_pos hc hy) he) (add_pos (add_pos (add_pos ha hx) hy) he)
    (add_pos (add_pos hb hx) hc)
    (show (a+b)+(c+y+e) < (a+x+y+e)+(b+x+c) by linarith)
    (show a+b < b+x+c by linarith)
    (show c+y+e < b+x+c by linarith)
  linarith

/-- The forbidden five-leaf pair whose five quartet resolutions all change. -/
theorem no_typeC {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    (hm : StrictMonoOn f (Set.Ici 0)) (p q : Quintet) : ¬ Matches f p q permC := by
  intro h
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h04 := h 0 4 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h14 := h 1 4 (by decide)
  have h23 := h 2 3 (by decide)
  have h24 := h 2 4 (by decide)
  simp [Quintet.dist, permC] at h01 h02 h03 h04 h12 h13 h14 h23 h24
  have h₁ : f (p.a+p.x+p.y+p.d)+f (p.b+p.x+p.y+p.e) <
      f (p.a+p.x+p.y+p.e)+f (p.b+p.x+p.y+p.d) := by linarith [q.hx, q.hy]
  have h₂ : f (p.a+p.x+p.c)+f (p.b+p.x+p.y+p.e) <
      f (p.a+p.x+p.y+p.e)+f (p.b+p.x+p.c) := by linarith [q.hy]
  have h₃ : f (p.b+p.x+p.y+p.e)+f (p.c+p.y+p.d) <
      f (p.b+p.x+p.y+p.d)+f (p.c+p.y+p.e) := by linarith [q.hy]
  have h₄ : f (p.a+p.x+p.y+p.d)+f (p.c+p.y+p.e) <
      f (p.a+p.x+p.y+p.e)+f (p.c+p.y+p.d) := by linarith [q.hx]
  have h₅ : f (p.a+p.x+p.y+p.d)+f (p.b+p.x+p.c) <
      f (p.a+p.x+p.c)+f (p.b+p.x+p.y+p.d) := by linarith [q.hx]
  have eq₁ : f (p.a+p.b)+f (p.c+p.y+p.e) =
      f (p.a+p.x+p.y+p.e)+f (p.b+p.x+p.c) := by linarith
  have eq₂ : f (p.a+p.b)+f (p.c+p.y+p.d) =
      f (p.b+p.x+p.y+p.d)+f (p.a+p.x+p.c) := by linarith
  have orders := (rectangle_reverse_iff hf p.ha p.hb
    (add_pos (add_pos p.hx p.hy) p.hd) (add_pos (add_pos p.hx p.hy) p.he)).mp
    (by simpa only [add_assoc] using h₁)
  rcases orders with horder | horder
  · exact oriented_obstruction hf hm p.ha p.hb p.hc p.hd p.he p.hx p.hy
      horder.1 (by linarith [horder.2]) h₂ h₃ h₄ eq₁
  · apply oriented_obstruction hf hm p.hb p.ha p.hc p.he p.hd p.hx p.hy
      horder.1 (by linarith [horder.2])
    · simpa only [add_comm] using h₅
    · exact h₄
    · exact h₃
    · simpa only [add_comm] using eq₂

/-- Power transforms with exponent greater than one cannot realize either forbidden pair. -/
theorem no_power_pair (p q : Quintet) {r : ℝ} (hr : 1 < r) :
    ¬ Matches (fun t : ℝ => t ^ r) p q permB ∧
    ¬ Matches (fun t : ℝ => t ^ r) p q permC := by
  have hf := strictConvexOn_rpow hr
  have hm := Real.strictMonoOn_rpow_Ici_of_exponent_pos (show 0 < r by linarith)
  exact ⟨no_typeB hf hm p q, no_typeC hf hm p q⟩

end GammaTopology
