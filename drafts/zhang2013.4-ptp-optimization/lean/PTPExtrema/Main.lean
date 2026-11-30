import PTPExtrema.Defs

namespace PTPExtrema

open Finset

private theorem mem_zero_join (a b : ℝ) (A B : Finset Summary) :
    (0, 0) ∈ join a b A B := by
  classical
  exact Finset.mem_insert_self _ _

private theorem mem_merge {a b : ℝ} {A B : Finset Summary} {x y : Summary}
    (hx : x ∈ A) (hy : y ∈ B) : merge a b x y ∈ join a b A B := by
  classical
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

private theorem join_cases {a b : ℝ} {A B : Finset Summary} {z : Summary}
    (hz : z ∈ join a b A B) :
    z = (0, 0) ∨ ∃ x ∈ A, ∃ y ∈ B, merge a b x y = z := by
  classical
  rcases Finset.mem_insert.mp hz with hz | hz
  · exact Or.inl hz
  · rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, heq⟩
    exact Or.inr ⟨x, (Finset.mem_product.mp hxy).1,
      y, (Finset.mem_product.mp hxy).2, heq⟩

/-- Every cut has its actual summary in the uncompressed recurrence. -/
theorem stats_mem {t : Tree} (c : Cut t) : stats c ∈ allStats t := by
  classical
  induction c with
  | stop t =>
      cases t with
      | leaf => simp [stats, allStats]
      | fork a b l r => exact mem_zero_join a b (allStats l) (allStats r)
  | @split a b l r cl cr ihl ihr => exact mem_merge ihl ihr

/-- Conversely the recurrence contains only actual cut summaries. -/
theorem stats_witness (t : Tree) {x : Summary} (hx : x ∈ allStats t) :
    ∃ c : Cut t, stats c = x := by
  classical
  induction t generalizing x with
  | leaf =>
      have hx0 : x = (0, 0) := by simpa [allStats] using hx
      exact ⟨Cut.stop Tree.leaf, hx0.symm⟩
  | fork a b l r ihl ihr =>
      rcases join_cases hx with hzero | ⟨p, hp, q, hq, heq⟩
      · exact ⟨Cut.stop (Tree.fork a b l r), hzero.symm⟩
      · obtain ⟨cl, hcl⟩ := ihl hp
        obtain ⟨cr, hcr⟩ := ihr hq
        refine ⟨Cut.split cl cr, ?_⟩
        simpa [stats, hcl, hcr] using heq

private theorem envelope_refl (A : Finset Summary) : Envelope A A := by
  refine ⟨fun _ hx => hx, ?_⟩
  intro x hx
  exact ⟨x, hx, x, hx, rfl, rfl, le_rfl, le_rfl⟩

private theorem envelope_trans {A B C : Finset Summary}
    (hAB : Envelope A B) (hBC : Envelope B C) : Envelope A C := by
  refine ⟨fun _ hx => hAB.1 (hBC.1 hx), ?_⟩
  intro x hx
  obtain ⟨lo, hlo, hi, hhi, hloc, hhic, hlox, hxhi⟩ := hAB.2 x hx
  obtain ⟨lo', hlo', _, _, hlo'c, _, hlo'lo, _⟩ := hBC.2 lo hlo
  obtain ⟨_, _, hi', hhi', _, hhi'c, _, hhi'hi⟩ := hBC.2 hi hhi
  exact ⟨lo', hlo', hi', hhi', hlo'c.trans hloc, hhi'c.trans hhic,
    hlo'lo.trans hlox, hxhi.trans hhi'hi⟩

/-- Finite extrema exist in each nonempty count fiber. -/
theorem trim_envelope (A : Finset Summary) : Envelope A (trim A) := by
  classical
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro x hx
  let F := A.filter (fun y => y.1 = x.1)
  have hF : F.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  obtain ⟨lo, hlo, hmin⟩ := Finset.exists_min_image F Prod.snd hF
  obtain ⟨hi, hhi, hmax⟩ := Finset.exists_max_image F Prod.snd hF
  have hloA : lo ∈ A := (Finset.mem_filter.mp hlo).1
  have hhiA : hi ∈ A := (Finset.mem_filter.mp hhi).1
  have hloc : lo.1 = x.1 := (Finset.mem_filter.mp hlo).2
  have hhic : hi.1 = x.1 := (Finset.mem_filter.mp hhi).2
  have hlot : lo ∈ trim A := by
    apply Finset.mem_filter.mpr
    refine ⟨hloA, Or.inl ?_⟩
    intro y hy hyc
    exact hmin y (Finset.mem_filter.mpr ⟨hy, hyc.trans hloc⟩)
  have hhit : hi ∈ trim A := by
    apply Finset.mem_filter.mpr
    refine ⟨hhiA, Or.inr ?_⟩
    intro y hy hyc
    exact hmax y (Finset.mem_filter.mpr ⟨hy, hyc.trans hhic⟩)
  have hxF : x ∈ F := Finset.mem_filter.mpr ⟨hx, rfl⟩
  exact ⟨lo, hlot, hi, hhit, hloc, hhic, hmin x hxF, hmax x hxF⟩

private theorem join_envelope {A A' B B' : Finset Summary} (a b : ℝ)
    (hA : Envelope A A') (hB : Envelope B B') :
    Envelope (join a b A B) (join a b A' B') := by
  classical
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases join_cases hz with hzero | ⟨x, hx, y, hy, heq⟩
    · rw [hzero]
      exact mem_zero_join a b A B
    · rw [← heq]
      exact mem_merge (hA.1 hx) (hB.1 hy)
  · intro z hz
    rcases join_cases hz with hzero | ⟨x, hx, y, hy, heq⟩
    · rw [hzero]
      exact ⟨(0, 0), mem_zero_join a b A' B',
        (0, 0), mem_zero_join a b A' B', rfl, rfl, le_rfl, le_rfl⟩
    · obtain ⟨xl, hxl, xh, hxh, hxlc, hxhc, hxll, hxhl⟩ := hA.2 x hx
      obtain ⟨yl, hyl, yh, hyh, hylc, hyhc, hyll, hyhl⟩ := hB.2 y hy
      rw [← heq]
      refine ⟨merge a b xl yl, mem_merge hxl hyl,
        merge a b xh yh, mem_merge hxh hyh, ?_, ?_, ?_, ?_⟩
      · simp [merge, hxlc, hylc]
      · simp [merge, hxhc, hyhc]
      · dsimp [merge]
        linarith
      · dsimp [merge]
        linarith

/-- Theorem 1: bottom-up compression loses no countwise length endpoint. -/
theorem table_envelope (t : Tree) : Envelope (allStats t) (table t) := by
  induction t with
  | leaf => exact envelope_refl {(0, 0)}
  | fork a b l r ihl ihr =>
      exact envelope_trans (join_envelope a b ihl ihr)
        (trim_envelope (join a b (table l) (table r)))

/-- Only two distinct summaries can survive at one count. -/
theorem trim_fiber_card_le_two (A : Finset Summary) (k : ℕ) :
    ((trim A).filter (fun x => x.1 = k)).card ≤ 2 := by
  classical
  let F := A.filter (fun x => x.1 = k)
  by_cases hF : F.Nonempty
  · obtain ⟨lo, hlo, hmin⟩ := Finset.exists_min_image F Prod.snd hF
    obtain ⟨hi, hhi, hmax⟩ := Finset.exists_max_image F Prod.snd hF
    have hloA := (Finset.mem_filter.mp hlo).1
    have hhiA := (Finset.mem_filter.mp hhi).1
    have hloc : lo.1 = k := (Finset.mem_filter.mp hlo).2
    have hhic : hi.1 = k := (Finset.mem_filter.mp hhi).2
    have hsub : (trim A).filter (fun x => x.1 = k) ⊆ {lo, hi} := by
      intro x hx
      obtain ⟨hxt, hxk⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxA, hxmin | hxmax⟩ := Finset.mem_filter.mp hxt
      · have hlen : x.2 = lo.2 := le_antisymm
          (hxmin lo hloA (hloc.trans hxk.symm))
          (hmin x (Finset.mem_filter.mpr ⟨hxA, hxk⟩))
        have heq : x = lo := Prod.ext (hxk.trans hloc.symm) hlen
        simp [heq]
      · have hlen : x.2 = hi.2 := le_antisymm
          (hmax x (Finset.mem_filter.mpr ⟨hxA, hxk⟩))
          (hxmax hi hhiA (hhic.trans hxk.symm))
        have heq : x = hi := Prod.ext (hxk.trans hhic.symm) hlen
        simp [heq]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have he : (trim A).filter (fun x => x.1 = k) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxt, hxk⟩ := Finset.mem_filter.mp hx
      exact hF ⟨x, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxt).1, hxk⟩⟩
    simp [he]

/-- The score difference is exactly affine in speciation length, not an assumed convexity. -/
theorem score_difference (t : Tree) (penalty : ℕ → ℝ) (rs rc : ℝ)
    {x y : Summary} (hk : x.1 = y.1) :
    logScore t penalty rs rc y - logScore t penalty rs rc x =
      (rc - rs) * (y.2 - x.2) := by
  unfold logScore
  rw [hk]
  ring

private theorem envelope_dominates {A B : Finset Summary} (h : Envelope A B)
    (t : Tree) (penalty : ℕ → ℝ) (rs rc : ℝ) {x : Summary} (hx : x ∈ A) :
    ∃ y ∈ B, y.1 = x.1 ∧ logScore t penalty rs rc x ≤ logScore t penalty rs rc y := by
  obtain ⟨lo, hlo, hi, hhi, hloc, hhic, hlox, hxhi⟩ := h.2 x hx
  by_cases hrate : rs ≤ rc
  · refine ⟨hi, hhi, hhic, ?_⟩
    have hd := score_difference t penalty rs rc hhic.symm
    have hp : 0 ≤ (rc - rs) * (hi.2 - x.2) :=
      mul_nonneg (sub_nonneg.mpr hrate) (sub_nonneg.mpr hxhi)
    linarith
  · refine ⟨lo, hlo, hloc, ?_⟩
    have hd := score_difference t penalty rs rc hloc.symm
    have hp : 0 ≤ (rc - rs) * (lo.2 - x.2) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_ge hrate))
        (sub_nonpos.mpr hlox)
    linarith

/-- Theorem 2: every actual cut/rate pair is dominated by an actually retained cut at the SAME rates. -/
theorem cut_dominated (t : Tree) (c : Cut t) (penalty : ℕ → ℝ) (rs rc : ℝ) :
    ∃ d : Cut t, stats d ∈ table t ∧ (stats d).1 = (stats c).1 ∧
      logScore t penalty rs rc (stats c) ≤ logScore t penalty rs rc (stats d) := by
  obtain ⟨y, hyt, hyk, hys⟩ := envelope_dominates (table_envelope t)
    t penalty rs rc (stats_mem c)
  obtain ⟨d, hd⟩ := stats_witness t ((table_envelope t).1 hyt)
  exact ⟨d, by simpa [hd] using hyt, by simpa [hd] using hyk, by simpa [hd] using hys⟩

/-- Theorem 2: joint optimization is unchanged for every fixed admissible rate domain. -/
theorem upper_bounds_iff (t : Tree) (admissible : ℝ → ℝ → Prop)
    (penalty : ℕ → ℝ) (u : ℝ) :
    UpperBound t (allStats t) admissible penalty u ↔
      UpperBound t (table t) admissible penalty u := by
  constructor
  · intro h x hx rs rc hr
    exact h x ((table_envelope t).1 hx) rs rc hr
  · intro h x hx rs rc hr
    obtain ⟨y, hy, _, hs⟩ := envelope_dominates (table_envelope t) t penalty rs rc hx
    exact hs.trans (h y hy rs rc hr)

/-- With ordered rates the upper length endpoint always dominates. -/
theorem ordered_endpoint (t : Tree) (penalty : ℕ → ℝ) (rs rc : ℝ)
    {x y : Summary} (hk : x.1 = y.1) (hxy : x.2 ≤ y.2) (hr : rs ≤ rc) :
    logScore t penalty rs rc x ≤ logScore t penalty rs rc y := by
  have hd := score_difference t penalty rs rc hk
  have hp : 0 ≤ (rc - rs) * (y.2 - x.2) :=
    mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hxy)
  linarith

/-- Theorem 4: an exact quadratic count-pair budget, independent of tree balance. -/
theorem pair_work_exact (t : Tree) :
    2 * pairWork t = internal t * (internal t + 1) := by
  induction t with
  | leaf => simp [pairWork, internal]
  | fork a b l r ihl ihr =>
      simp only [pairWork, internal]
      nlinarith

/-- An envelope has exactly the same extrema as the full set. -/
theorem trim_eq_of_envelope {A B : Finset Summary} (h : Envelope A B) :
    trim A = trim B := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hxA, hxmin | hxmax⟩ := Finset.mem_filter.mp hx
    · obtain ⟨lo, hlo, hi, hhi, hloc, hhic, hlox, hxhi⟩ := h.2 x hxA
      have heq : x = lo := Prod.ext hloc.symm
        (le_antisymm (hxmin lo (h.1 hlo) hloc) hlox)
      apply Finset.mem_filter.mpr
      refine ⟨heq.symm ▸ hlo, Or.inl ?_⟩
      intro y hy hyc
      exact hxmin y (h.1 hy) hyc
    · obtain ⟨lo, hlo, hi, hhi, hloc, hhic, hlox, hxhi⟩ := h.2 x hxA
      have heq : x = hi := Prod.ext hhic.symm
        (le_antisymm hxhi (hxmax hi (h.1 hhi) hhic))
      apply Finset.mem_filter.mpr
      refine ⟨heq.symm ▸ hhi, Or.inr ?_⟩
      intro y hy hyc
      exact hxmax y (h.1 hy) hyc
  · intro hx
    obtain ⟨hxB, hxmin | hxmax⟩ := Finset.mem_filter.mp hx
    · apply Finset.mem_filter.mpr
      refine ⟨h.1 hxB, Or.inl ?_⟩
      intro y hy hyc
      obtain ⟨lo, hlo, _, _, hloc, _, hlox, _⟩ := h.2 y hy
      exact (hxmin lo hlo (hloc.trans hyc)).trans hlox
    · apply Finset.mem_filter.mpr
      refine ⟨h.1 hxB, Or.inr ?_⟩
      intro y hy hyc
      obtain ⟨_, _, hi, hhi, _, hhic, _, hyhi⟩ := h.2 y hy
      exact hyhi.trans (hxmax hi hhi (hhic.trans hyc))

/-- Streaming min/max updates compute the same trim without pairwise filtering. -/
theorem trim_insert (A : Finset Summary) (z : Summary) :
    trim (insert z A) = trim (insert z (trim A)) := by
  classical
  apply trim_eq_of_envelope
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr ((trim_envelope A).1 h))
  · intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · subst x
      exact ⟨z, Finset.mem_insert_self _ _, z, Finset.mem_insert_self _ _,
        rfl, rfl, le_rfl, le_rfl⟩
    · obtain ⟨lo, hlo, hi, hhi, hloc, hhic, hlox, hxhi⟩ := (trim_envelope A).2 x h
      exact ⟨lo, Finset.mem_insert_of_mem hlo, hi, Finset.mem_insert_of_mem hhi,
        hloc, hhic, hlox, hxhi⟩

/-- Species count is one more than the number of expanded internal vertices. -/
theorem species_count_eq {t : Tree} (c : Cut t) :
    speciesCount c = (stats c).1 + 1 := by
  induction c with
  | stop t => simp [speciesCount, stats]
  | @split a b l r cl cr ihl ihr =>
      dsimp [speciesCount, stats, merge]
      omega

/-- Every feasible count is within the number of internal vertices. -/
theorem stats_count_le {t : Tree} (c : Cut t) : (stats c).1 ≤ internal t := by
  induction c with
  | stop t => simp [stats]
  | @split a b l r cl cr ihl ihr =>
      dsimp [stats, merge, internal]
      omega

theorem table_count_le (t : Tree) {x : Summary} (hx : x ∈ table t) :
    x.1 ≤ internal t := by
  obtain ⟨c, hc⟩ := stats_witness t ((table_envelope t).1 hx)
  simpa [hc] using stats_count_le c

theorem table_fiber_card_le_two (t : Tree) (k : ℕ) :
    ((table t).filter (fun x => x.1 = k)).card ≤ 2 := by
  classical
  cases t with
  | leaf =>
      have h : ((table Tree.leaf).filter (fun x => x.1 = k)).card ≤
          (table Tree.leaf).card := Finset.card_le_card (Finset.filter_subset _ _)
      exact h.trans (by simp [table])
  | fork a b l r => exact trim_fiber_card_le_two _ k

/-- Theorem 1: a linear number of retained states per subtree. -/
theorem table_card_le (t : Tree) : (table t).card ≤ 2 * (internal t + 1) := by
  classical
  have hmap : ∀ x ∈ table t, x.1 ∈ Finset.range (internal t + 1) := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (table_count_le t hx))
  calc
    (table t).card = ∑ k ∈ Finset.range (internal t + 1),
        ((table t).filter (fun x => x.1 = k)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _k ∈ Finset.range (internal t + 1), 2 :=
      Finset.sum_le_sum (fun k _ => table_fiber_card_le_two t k)
    _ = 2 * (internal t + 1) := by simp [Nat.mul_comm]

/-- The standard exponential MLE inequality, proved rather than assumed. -/
theorem exponential_mle (n s rate : ℝ) (hn : 0 < n) (hs : 0 < s)
    (hr : 0 < rate) :
    n * Real.log rate - rate * s ≤ n * Real.log (n / s) - n := by
  have hm : 0 < n / s := div_pos hn hs
  have hx : 0 < rate / (n / s) := div_pos hr hm
  have hlog : Real.log rate - Real.log (n / s) ≤ rate / (n / s) - 1 := by
    rw [← Real.log_div (ne_of_gt hr) (ne_of_gt hm)]
    exact Real.log_le_sub_one_of_pos hx
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hn)
  have halg : n * (rate / (n / s) - 1) = rate * s - n := by
    field_simp [ne_of_gt hn, ne_of_gt hs]
    <;> ring
  rw [halg] at hmul
  nlinarith

theorem exponential_mle_attained (n s : ℝ) (hs : 0 < s) :
    n * Real.log (n / s) - (n / s) * s = n * Real.log (n / s) - n := by
  rw [div_mul_cancel₀ n (ne_of_gt hs)]

/-- In the reversed-mean case the ordered-rate optimum is the pooled fit. -/
theorem ordered_pooled_bound (a b A B rs rc : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (hrs : 0 < rs) (hrc : 0 < rc) (horder : rs ≤ rc)
    (hmeans : b * A ≤ a * B) :
    a * Real.log rs - rs * A + (b * Real.log rc - rc * B) ≤
      (a + b) * Real.log ((a + b) / (A + B)) - (a + b) := by
  let r : ℝ := (a + b) / (A + B)
  have hab : 0 < a + b := add_pos ha hb
  have hAB : 0 < A + B := add_pos hA hB
  have hr : 0 < r := div_pos hab hAB
  have hslog : Real.log rs - Real.log r ≤ rs / r - 1 := by
    rw [← Real.log_div (ne_of_gt hrs) (ne_of_gt hr)]
    exact Real.log_le_sub_one_of_pos (div_pos hrs hr)
  have hclog : Real.log rc - Real.log r ≤ rc / r - 1 := by
    rw [← Real.log_div (ne_of_gt hrc) (ne_of_gt hr)]
    exact Real.log_le_sub_one_of_pos (div_pos hrc hr)
  have hs := mul_le_mul_of_nonneg_left hslog (le_of_lt ha)
  have hc := mul_le_mul_of_nonneg_left hclog (le_of_lt hb)
  let d : ℝ := (a * B - b * A) / (a + b)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hmeans) (le_of_lt hab)
  have hh : d * (rs - rc) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr horder)
  have halg : a * (rs / r - 1) + b * (rc / r - 1) - rs * A - rc * B =
      d * (rs - rc) - (a + b) := by
    dsimp [r, d]
    field_simp [ne_of_gt hab, ne_of_gt hAB]
    <;> ring
  change a * Real.log rs - rs * A + (b * Real.log rc - rc * B) ≤
    (a + b) * Real.log r - (a + b)
  nlinarith

/-- The pooled bound is attained when both rates equal the pooled estimate. -/
theorem ordered_pooled_attained (a b A B : ℝ) (h : 0 < A + B) :
    a * Real.log ((a + b) / (A + B)) - ((a + b) / (A + B)) * A +
      (b * Real.log ((a + b) / (A + B)) - ((a + b) / (A + B)) * B) =
      (a + b) * Real.log ((a + b) / (A + B)) - (a + b) := by
  have hc : ((a + b) / (A + B)) * (A + B) = a + b :=
    div_mul_cancel₀ (a + b) (ne_of_gt h)
  nlinarith

end PTPExtrema
