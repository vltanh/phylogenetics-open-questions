import MSTCertificates.Certificates

open scoped BigOperators

namespace MSTCertificates

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

theorem cutStep_triangle (c : α → Bool) (a b z : α) :
    cutStep c a z ≤ cutStep c a b + cutStep c b z := by
  by_cases haz : c a = c z
  · simp [cutStep, haz]
  · by_cases hab : c a = c b
    · have hbz : c b ≠ c z := fun h => haz (hab.trans h)
      simp [cutStep, haz, hab, hbz]
    · simp [cutStep, haz, hab]

theorem Route.crossings_endpoints {a b : α} (p : Route a b) (c : α → Bool) :
    cutStep c a b ≤ p.crossings c := by
  induction p with
  | nil a => simp [cutStep, Route.crossings]
  | @step a z b p ih =>
      have ht := cutStep_triangle c a z b
      simp only [Route.crossings]
      omega

theorem Route.crossings_via {a b : α} (p : Route a b) (c : α → Bool) :
    ∀ v ∈ p.nodes, cutStep c a v + cutStep c v b ≤ p.crossings c := by
  induction p with
  | nil a =>
      intro v hv
      have hv' : v = a := by simpa [Route.nodes] using hv
      subst v
      simp [cutStep, Route.crossings]
  | @step a z b p ih =>
      intro v hv
      rcases Finset.mem_insert.mp hv with he | hv
      · subst v
        simpa [cutStep] using (Route.step p : Route a b).crossings_endpoints c
      · have h := ih v hv
        have ht := cutStep_triangle c a z v
        simp only [Route.crossings]
        omega

/-- A walk covering both sides crosses a cut twice, except that different
endpoint sides save one crossing. -/
theorem Route.crossing_lower {a b : α} (p : Route a b) (c : α → Bool)
    (hs : ∃ x ∈ p.nodes, ∃ y ∈ p.nodes, c x ≠ c y) :
    2 ≤ p.crossings c + cutStep c a b := by
  rcases hs with ⟨x, hx, y, hy, hxy⟩
  by_cases hab : c a = c b
  · by_cases hax : c a = c x
    · have hay : c a ≠ c y := fun h => hxy (hax.symm.trans h)
      have hyb : c y ≠ c b := fun h => hay (hab.trans h.symm)
      have hv := p.crossings_via c y hy
      simp only [cutStep, if_neg hay, if_neg hyb] at hv
      simp only [cutStep, if_pos hab]
      omega
    · have hxb : c x ≠ c b := fun h => hax (hab.trans h.symm)
      have hv := p.crossings_via c x hx
      simp only [cutStep, if_neg hax, if_neg hxb] at hv
      simp only [cutStep, if_pos hab]
      omega
  · have he := p.crossings_endpoints c
    simp only [cutStep, if_neg hab] at he ⊢
    omega

theorem Route.cut_cost {a b : α} (p : Route a b)
    (c : ι → α → Bool) (w : ι → ℝ) :
    p.cost (cutMetric c w) = ∑ i, w i * (p.crossings (c i) : ℝ) := by
  induction p with
  | nil a => simp [Route.cost, Route.crossings]
  | @step a z b p ih =>
      simp only [Route.cost, Route.crossings, Nat.cast_add, mul_add, Finset.sum_add_distrib,
        cutMetric, ih]

theorem Route.residual_decomposition {a b : α} (p : Route a b)
    (d : α → α → ℝ) (c : ι → α → Bool) (w : ι → ℝ) :
    p.cost d = p.cost (residual d c w) + p.cost (cutMetric c w) := by
  induction p with
  | nil a => simp [Route.cost]
  | step p ih => simp only [Route.cost, residual]; linarith

theorem Route.cut_lower {a b : α} (p : Route a b)
    (c : ι → α → Bool) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, ∃ x ∈ p.nodes, ∃ y ∈ p.nodes, c i x ≠ c i y) :
    2 * (∑ i, w i) ≤ p.cost (cutMetric c w) + cutMetric c w a b := by
  have hh : ∀ i, 2 * w i ≤
      w i * (p.crossings (c i) : ℝ) + w i * (cutStep (c i) a b : ℝ) := by
    intro i
    have hn := p.crossing_lower (c i) (hs i)
    have hr : (2 : ℝ) ≤ (p.crossings (c i) : ℝ) + (cutStep (c i) a b : ℝ) := by
      exact_mod_cast hn
    have hmul := mul_le_mul_of_nonneg_left hr (hw i)
    nlinarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hh i)
  simpa [Finset.mul_sum, Finset.sum_add_distrib, Route.cut_cost, cutMetric] using hsum

/-- Paper Theorem 9: a finite-cut residual-MST certificate. The residual need
not satisfy the triangle inequality; shortcutting uses only the original metric. -/
theorem split_certificate_bound {d : α → α → ℝ} (hd : DistanceLaw d)
    {S : Finset α} (c : ι → α → Bool) (w : ι → ℝ)
    (hc : AdmissibleCuts d S c w) {N : ℝ} (hN : IsMST (residual d c w) S N)
    (a b : α) (ha : a ∈ S) (hb : b ∈ S) (t : Tree α) (ht : S ⊆ t.nodes) :
    splitCertificate d c w N a b ≤ t.cost d := by
  rcases t.open_walk hd a (ht ha) b (ht hb) with ⟨p, hp, hpCost⟩
  rcases p.shortcut hd S ha hb (Finset.Subset.trans ht hp) with ⟨q, hq, hqCost⟩
  have hr := hN.2 q.asTree (by simpa using hq)
  rw [Route.asTree_cost] at hr
  have hs : ∀ i, ∃ x ∈ q.nodes, ∃ y ∈ q.nodes, c i x ≠ c i y := by
    intro i
    simpa [hq] using hc.splits i
  have hcut := q.cut_lower c w hc.nonnegative hs
  have hdecomp := q.residual_decomposition d c w
  unfold splitCertificate
  linarith

/-- Paper Theorem 9, maximum-residual form used by the certificate checker. -/
theorem split_diameter_certificate {d : α → α → ℝ} (hd : DistanceLaw d)
    {S : Finset α} (c : ι → α → Bool) (w : ι → ℝ)
    (hc : AdmissibleCuts d S c w) {N R : ℝ}
    (hN : IsMST (residual d c w) S N) (hR : IsDiameter (residual d c w) S R)
    (t : Tree α) (ht : S ⊆ t.nodes) :
    (∑ i, w i) + (N + R) / 2 ≤ t.cost d := by
  rcases hR.2 with ⟨a, ha, b, hb, he⟩
  have h := split_certificate_bound hd c w hc hN a b ha hb t ht
  unfold splitCertificate at h
  unfold residual at he
  linarith

theorem Tree.zero_cost_of (d : α → α → ℝ) (t : Tree α) :
    (∀ x ∈ t.nodes, ∀ y ∈ t.nodes, d x y = 0) → t.cost d = 0 := by
  induction t with
  | tip a => intro _; rfl
  | graft t u ih₁ ih₂ =>
      intro h
      have ht := ih₁ (by
        intro x hx y hy
        exact h x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy))
      have hu := ih₂ (by
        intro x hx y hy
        exact h x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy))
      have he := h t.root (Finset.mem_union_left _ t.root_mem)
        u.root (Finset.mem_union_right _ u.root_mem)
      simp [Tree.cost, ht, hu, he]

theorem zero_mst (d : α → α → ℝ) (S : Finset α) (hne : S.Nonempty)
    (hd : ∀ x ∈ S, ∀ y ∈ S, d x y = 0) : IsMST d S 0 := by
  constructor
  · rcases hne with ⟨a, ha⟩
    rcases finite_star (d := d) a S with ⟨t, _, ht, hc⟩
    refine ⟨t, by simpa [Finset.insert_eq_of_mem ha] using ht, ?_⟩
    rw [hc]
    exact Finset.sum_eq_zero (fun x hx => hd a ha x hx)
  · intro t ht
    have h := t.zero_cost_of d (by simpa [ht] using hd)
    simp [h]

/-- Paper Corollary 10(a): exact cut decomposition gives the total cut weight
as a certified lower bound. This does not assume ancestral strings exist. -/
theorem exact_cut_lower_bound {d : α → α → ℝ} (hd : DistanceLaw d)
    {S : Finset α} (hne : S.Nonempty) (c : ι → α → Bool) (w : ι → ℝ)
    (hc : AdmissibleCuts d S c w)
    (he : ∀ x ∈ S, ∀ y ∈ S, d x y = cutMetric c w x y)
    (t : Tree α) (ht : S ⊆ t.nodes) : (∑ i, w i) ≤ t.cost d := by
  rcases hne with ⟨a, ha⟩
  have hz : IsMST (residual d c w) S 0 := zero_mst _ S ⟨a, ha⟩ (by
    intro x hx y hy
    simp [residual, he x hx y hy])
  have h := split_certificate_bound hd c w hc hz a a ha ha t ht
  unfold splitCertificate at h
  rw [he a ha a ha] at h
  linarith

/-- Paper Corollary 10(b): an actual realizing tree is the extra hypothesis
needed to conclude exact evolutionary-tree optimality. -/
theorem exact_cut_realization {d : α → α → ℝ} (hd : DistanceLaw d)
    {S : Finset α} (hne : S.Nonempty) (c : ι → α → Bool) (w : ι → ℝ)
    (hc : AdmissibleCuts d S c w)
    (he : ∀ x ∈ S, ∀ y ∈ S, d x y = cutMetric c w x y)
    (t : Tree α) (ht : S ⊆ t.nodes) (hw : t.cost d = ∑ i, w i) :
    IsSteinerOptimum d S (∑ i, w i) := by
  exact ⟨⟨t, ht, hw⟩, fun u hu => exact_cut_lower_bound hd hne c w hc he u hu⟩

end MSTCertificates
