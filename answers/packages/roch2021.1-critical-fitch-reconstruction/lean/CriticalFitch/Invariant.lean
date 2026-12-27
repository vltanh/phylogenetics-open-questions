import CriticalFitch.Probability

namespace CriticalFitch

open scoped BigOperators

private noncomputable def vertex : Fin 3 → Message := ![⟨0, 0⟩, ⟨2 / 3, 0⟩, ⟨1, 1⟩]
private noncomputable def bary (a : Message) : Fin 3 → ℝ :=
  ![(2 + a.u - 3 * a.d) / 2, 3 * (a.d - a.u) / 2, a.u]
private def slack (a : Message) : Fin 3 → ℝ :=
  ![a.u, a.d - a.u, 2 + a.u - 3 * a.d]

private theorem triangle_iff_slack (a : Message) :
    InTriangle a ↔ ∀ k, 0 ≤ slack a k := by
  constructor
  · rintro ⟨h0, h1, h2⟩ k
    fin_cases k <;> simp [slack] <;> linarith
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    norm_num [slack] at h0 h1 h2
    exact ⟨h0, by linarith, by linarith⟩

private theorem bary_nonneg (a : Message) (h : InTriangle a) (i : Fin 3) :
    0 ≤ bary a i := by
  rcases h with ⟨h0, h1, h2⟩
  fin_cases i <;> simp [bary] <;> linarith

/-- A separately affine map is determined by the nine pairs of triangle vertices. -/
private theorem slack_barycentric (θ : ℝ) (a b : Message) (k : Fin 3) :
    slack (combine θ a b) k =
      ∑ i : Fin 3, ∑ j : Fin 3,
        bary a i * bary b j * slack (combine θ (vertex i) (vertex j)) k := by
  fin_cases k <;>
    norm_num [slack, combine, bary, vertex, Fin.sum_univ_succ] <;> ring

private theorem vertex_slack (θ : ℝ) (hlo : (3 / 4 : ℝ) ≤ θ) (hhi : θ ≤ 1)
    (i j k : Fin 3) : 0 ≤ slack (combine θ (vertex i) (vertex j)) k := by
  have hθ : 0 ≤ θ := by linarith
  have hsqlo : (9 / 16 : ℝ) ≤ θ ^ 2 := by nlinarith [sq_nonneg (θ - 3 / 4)]
  have hsqhi : θ ^ 2 ≤ θ := by
    nlinarith [mul_nonneg hθ (sub_nonneg.mpr hhi)]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [slack, combine, vertex] <;> nlinarith [sq_nonneg (θ - 1)]

theorem combine_invariant (θ : ℝ) (a b : Message)
    (hlo : (3 / 4 : ℝ) ≤ θ) (hhi : θ ≤ 1)
    (ha : InTriangle a) (hb : InTriangle b) : InTriangle (combine θ a b) := by
  apply (triangle_iff_slack _).2
  intro k
  rw [slack_barycentric]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (bary_nonneg a ha i) (bary_nonneg b hb j))
    (vertex_slack θ hlo hhi i j k)

theorem combine_lower (θ δ : ℝ) (a b : Message)
    (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ha : InTriangle a) (hb : InTriangle b) (had : δ ≤ a.d) (hbd : δ ≤ b.d) :
    θ / 3 * δ * (4 - δ) ≤ (combine θ a b).d := by
  have hab := triangle_bounds a ha
  have hbb := triangle_bounds b hb
  have he1 : 0 ≤ a.d * (b.d - b.u) :=
    mul_nonneg hab.1 (sub_nonneg.mpr hb.2.1)
  have he2 : 0 ≤ b.d * (a.d - a.u) :=
    mul_nonneg hbb.1 (sub_nonneg.mpr ha.2.1)
  have he3 : 0 ≤ (a.d - δ) * (2 - b.d) :=
    mul_nonneg (sub_nonneg.mpr had) (by linarith [hbb.2.1])
  have he4 : 0 ≤ (b.d - δ) * (2 - δ) :=
    mul_nonneg (sub_nonneg.mpr hbd) (by linarith)
  have hfirst : θ / 3 * (2 * a.d + 2 * b.d - a.d * b.d) ≤
      (combine θ a b).d := by
    have hprod := mul_nonneg (by positivity : 0 ≤ θ / 6) (add_nonneg he1 he2)
    dsimp [combine]
    nlinarith only [hprod]
  have hpoly : δ * (4 - δ) ≤ 2 * a.d + 2 * b.d - a.d * b.d := by
    nlinarith only [he3, he4]
  have hsecond := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ θ / 3)
  nlinarith only [hfirst, hsecond]

theorem barrier_messages (θ δ : ℕ → ℝ) (h : Barrier θ δ) (n : ℕ) (t : Cut) :
    InTriangle (message θ n t) ∧ δ n ≤ (message θ n t).d := by
  induction t generalizing n with
  | leaf =>
      constructor
      · norm_num [message, leafMessage, InTriangle]
      · simpa [message, leafMessage] using (h.2.1 n).2
  | fork l r hl hr =>
      have hL := hl (n + 1)
      have hR := hr (n + 1)
      constructor
      · exact combine_invariant (θ n) _ _ (h.1 n).1 (h.1 n).2 hL.1 hR.1
      · exact (h.2.2 n).trans (combine_lower (θ n) (δ (n + 1)) _ _
          (by linarith [(h.1 n).1]) (h.2.1 (n + 1)).1 (h.2.1 (n + 1)).2
          hL.1 hR.1 hL.2 hR.2)

theorem barrier_accuracy (θ δ : ℕ → ℝ) (h : Barrier θ δ) (n : ℕ) (t : Cut) :
    (1 + δ n) / 2 ≤ accuracy θ n t := by
  rw [accuracy_eq_bias]
  linarith [(barrier_messages θ δ h n t).2]

end CriticalFitch
