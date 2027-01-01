module

public import CasterGTR.History

/-!
# The common limit of the binary resolutions

A single draw of all clocks and choices couples the resolutions at every
cherry width. For each positive cherry clock the limiting genealogy differs
from the resolved one only in its terminal lengths once the width is small.
-/

@[expose] public noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Wastral Phylogenetics

namespace CasterGTR.History

def evaluate (D : Contrast) (g : Raw) : ℝ := D g.1 g.2.1 g.2.2

def average (D : Contrast) (o : Leaves) (v : Leaves → ℝ) (r τ T : ℝ) :=
  ∫ a, evaluate D (boundary o (tips o v τ T) r T a) ∂trial

private def resolvedTips (b : Bool) (o : Leaves) (v : Leaves → ℝ)
    (r τ T h z : ℝ) (i : Leaves) : ℝ :=
  let q : Fin 3 := if b then 0 else 1
  if i = o then v i * (τ+T) else
    if i = mate o q then v i * τ else v i * (τ-h) + r * min z h

section Measurability

variable {Ω : Type} [MeasurableSpace Ω]

private theorem measurable_attach {g : Ω → Raw} {s : Ω → Leaves → ℝ} {x : Ω → ℝ}
    (hg : Measurable g) (hs : Measurable s) (hx : Measurable x) :
    Measurable fun a => attach (g a) (s a) (x a) :=
  hg.fst.prodMk ((hs.add hg.snd.fst).prodMk (hx.add hg.snd.snd))

theorem measurable_lastThree (q : Fin 3) (i j : Leaves) (r : ℝ) :
    Measurable (lastThree q i j r) := by
  have h (n : Fin 3) : Measurable fun ω : Sources =>
      r * ω.clock 2 1 + if ω.pick3 2 = n then 2*r * ω.clock 2 0 else 0 :=
    (measurable_const.mul (measurable_clock 2 1)).add
      (Measurable.ite (measurableSet_eq_fun (measurable_pick3 2) measurable_const)
        (measurable_const.mul (measurable_clock 2 0)) measurable_const)
  refine measurable_const.prodMk ((Measurable.of_eval fun k => ?_).prodMk (h 0))
  by_cases hi : k = i
  · simpa only [hi, ↓reduceIte] using h 1
  simp only [hi, ↓reduceIte]
  by_cases hj : k = j
  · simpa only [hj, ↓reduceIte] using h 2
  simp only [hj, ↓reduceIte]
  exact measurable_const

theorem measurable_lastFour (o : Leaves) (r : ℝ) : Measurable (lastFour o r) := by
  let q (p : Fin 6) := Fin.ofNat 3 p.val
  let i (p : Fin 6) := if p.val < 3 then o else mate o (q p + 1)
  let j (p : Fin 6) := if p.val < 3 then mate o (q p) else mate o (q p + 2)
  have hf : Measurable fun p : Fin 6 × Sources => lastThree (q p.1) (i p.1) (j p.1) r p.2 :=
    measurable_from_prod_countable_right fun p => measurable_lastThree (q p) (i p) (j p) r
  exact measurable_attach (hf.comp ((measurable_pick4 2).prodMk measurable_id))
    (Measurable.of_eval fun _ => measurable_const.mul (measurable_clock 2 2)) measurable_const

private theorem measurable_shift {s : Ω → Leaves → ℝ} {x : Ω → ℝ}
    (i : Leaves) (hs : Measurable s) (hx : Measurable x) :
    Measurable fun a => shift (s a) i (x a) := by
  refine Measurable.of_eval fun k => ((measurable_pi_apply k).comp hs).add ?_
  by_cases h : k = i
  · simpa only [h, ↓reduceIte] using hx
  · simp only [h, ↓reduceIte]
    exact measurable_const

private theorem measurable_ingroup {s : Ω → Leaves → ℝ} {x : Ω → ℝ}
    (o : Leaves) (hs : Measurable s) (hx : Measurable x) :
    Measurable fun a => ingroup (s a) o (x a) := by
  refine Measurable.of_eval fun k => ((measurable_pi_apply k).comp hs).add ?_
  by_cases h : k = o
  · simp only [h, ↓reduceIte]
    exact measurable_const
  · simpa only [h, ↓reduceIte] using hx

private theorem measurable_finish (o : Leaves) (r : ℝ)
    {q : Ω → Fin 3} {s : Ω → Leaves → ℝ} {x t v : Ω → ℝ} {ω : Ω → Sources}
    (hq : Measurable q) (hs : Measurable s) (hx : Measurable x) (ht : Measurable t)
    (hv : Measurable v) (hω : Measurable ω) :
    Measurable fun a => finish o (q a) (s a) (x a) r (t a) (v a) (ω a) := by
  let f : Fin 3 × Ω → Raw := fun p =>
    finish o p.1 (s p.2) (x p.2) r (t p.2) (v p.2) (ω p.2)
  suffices hf : Measurable f from hf.comp (hq.prodMk measurable_id)
  apply measurable_from_prod_countable_right
  intro q'
  dsimp only [f, finish]
  refine Measurable.ite (measurableSet_lt hv ht) ?_ ?_
  · exact measurable_const.prodMk
      ((measurable_shift o (measurable_shift _ hs (measurable_const.mul hv))
        ((measurable_const.mul (ht.sub hv)).add
          (measurable_const.mul ((measurable_clock 2 0).comp hω)))).prodMk
        (hx.add (measurable_const.mul hv)))
  · exact measurable_attach ((measurable_lastThree _ _ _ _).comp hω)
      (measurable_shift _ hs (measurable_const.mul ht)) (hx.add (measurable_const.mul ht))

private theorem measurable_boundary_aux (o : Leaves) (r T : ℝ)
    {s : Ω → Leaves → ℝ} {a : Ω → Trial} (hs : Measurable s) (ha : Measurable a) :
    Measurable fun w => boundary o (s w) r T (a w) := by
  dsimp only [boundary]
  exact Measurable.ite (measurableSet_lt ha.fst measurable_const)
    (measurable_finish o r ha.snd.snd.fst (measurable_ingroup o hs (measurable_const.mul ha.fst))
      measurable_const (measurable_const.sub ha.fst) ha.snd.fst ha.snd.snd.snd)
    (measurable_attach ((measurable_lastFour o r).comp ha.snd.snd.snd)
      (measurable_ingroup o hs measurable_const) measurable_const)

theorem measurable_boundary (o : Leaves) (s : Leaves → ℝ) (r T : ℝ) :
    Measurable (boundary o s r T) :=
  measurable_boundary_aux o r T measurable_const measurable_id

theorem measurable_draw (b : Bool) (o : Leaves) (v : Leaves → ℝ) (r τ T h : ℝ) :
    Measurable (draw b o v r τ T h) := by
  have hs : Measurable fun a : Draw => resolvedTips b o v r τ T h a.1 := by
    refine Measurable.of_eval fun i => ?_
    dsimp only [resolvedTips]
    split_ifs <;> fun_prop
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    (measurable_finish o r measurable_const hs
      (measurable_const.mul (measurable_const.sub measurable_fst))
      measurable_const measurable_snd.snd.fst measurable_snd.snd.snd.snd)
    (measurable_boundary_aux o r T hs measurable_snd)

end Measurability

theorem width_pos {τ : ℝ} (hτ : 0 < τ) (n : ℕ) : 0 < width τ n := by
  unfold width
  positivity

theorem width_lt {τ : ℝ} (hτ : 0 < τ) (n : ℕ) : width τ n < τ :=
  div_lt_self hτ (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem width_limit (τ : ℝ) : Tendsto (width τ) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop).const_div_atTop τ

private def Valid (g : Raw) : Prop := (∀ i, 0 ≤ g.2.1 i) ∧ 0 < g.2.2

private theorem attach_valid {g : Raw} {s : Leaves → ℝ} {x : ℝ}
    (hg : Valid g) (hs : ∀ k, 0 ≤ s k) (hx : 0 ≤ x) : Valid (attach g s x) :=
  ⟨fun k => add_nonneg (hs k) (hg.1 k), add_pos_of_nonneg_of_pos hx hg.2⟩

private theorem shift_nonneg {s : Leaves → ℝ} {x : ℝ} (i : Leaves)
    (hs : ∀ k, 0 ≤ s k) (hx : 0 ≤ x) (k : Leaves) : 0 ≤ shift s i x k := by
  unfold shift
  exact add_nonneg (hs k) (by split <;> positivity)

private theorem ingroup_nonneg {s : Leaves → ℝ} {x : ℝ} (o : Leaves)
    (hs : ∀ k, 0 ≤ s k) (hx : 0 ≤ x) (k : Leaves) : 0 ≤ ingroup s o x k := by
  unfold ingroup
  exact add_nonneg (hs k) (by split <;> positivity)

theorem lastThree_valid (q : Fin 3) (i j : Leaves) {r : ℝ} {ω : Sources}
    (hr : 0 < r) (hω : PosClocks ω) :
    let g := lastThree q i j r ω
    (∀ k, 0 ≤ g.2.1 k) ∧ 0 < g.2.2 := by
  obtain ⟨_, _, _, h₀, h₁, _⟩ := hω
  dsimp only [lastThree]
  constructor
  · intro k
    split_ifs <;> positivity
  · split <;> positivity

theorem lastFour_valid (o : Leaves) {r : ℝ} {ω : Sources}
    (hr : 0 < r) (hω : PosClocks ω) :
    let g := lastFour o r ω
    (∀ k, 0 ≤ g.2.1 k) ∧ 0 < g.2.2 := by
  change Valid (lastFour o r ω)
  dsimp only [lastFour]
  refine attach_valid (lastThree_valid _ _ _ hr hω) ?_ le_rfl
  exact fun _ => (mul_pos hr hω.2.2.2.2.2).le

private theorem finish_valid (o : Leaves) (q : Fin 3) {s : Leaves → ℝ}
    {x r t v : ℝ} {ω : Sources} (hs : ∀ k, 0 ≤ s k) (hx : 0 ≤ x)
    (hr : 0 < r) (ht : 0 ≤ t) (hv : 0 < v) (hω : PosClocks ω) :
    Valid (finish o q s x r t v ω) := by
  dsimp only [finish]
  split
  next hv' =>
    have hw : 0 < ω.clock 2 0 := hω.2.2.2.1
    have htv := sub_pos.mpr hv'
    exact ⟨shift_nonneg o (shift_nonneg _ hs (mul_pos hr hv).le) (by positivity),
      add_pos_of_nonneg_of_pos hx (mul_pos hr hv)⟩
  next =>
    exact attach_valid (lastThree_valid _ _ _ hr hω)
      (shift_nonneg _ hs (mul_nonneg hr.le ht)) (add_nonneg hx (mul_nonneg hr.le ht))

private theorem boundary_valid_of_pos (o : Leaves) {s : Leaves → ℝ} {r T : ℝ} {a : Trial}
    (hs : ∀ k, 0 ≤ s k) (hr : 0 < r) (hT : 0 < T)
    (hu : 0 < a.1) (hv : 0 < a.2.1) (hω : PosClocks a.2.2.2) :
    Valid (boundary o s r T a) := by
  dsimp only [boundary]
  split
  next h =>
    exact finish_valid _ _ (ingroup_nonneg o hs (mul_pos hr hu).le) le_rfl hr
      (sub_pos.mpr h).le hv hω
  next =>
    exact attach_valid (lastFour_valid o hr hω)
      (ingroup_nonneg o hs (mul_pos hr hT).le) le_rfl

private theorem trial_pos :
    ∀ᵐ a ∂trial, 0 < a.1 ∧ 0 < a.2.1 ∧ PosClocks a.2.2.2 := by
  unfold trial late
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pos_expMeasure 3),
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_pos_expMeasure 1)),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae ae_posClocks))] with a hu hv hω
  exact ⟨hu, hv, hω⟩

variable (b : Bool) (o : Leaves) (v : Leaves → ℝ) (r τ T : ℝ)

theorem boundary_valid (hv : ∀ i, 0 < v i) (hr : 0 < r) (hτ : 0 < τ) (hT : 0 < T) :
    ∀ᵐ a ∂trial,
      let g := boundary o (tips o v τ T) r T a
      (∀ i, 0 ≤ g.2.1 i) ∧ 0 < g.2.2 := by
  filter_upwards [trial_pos] with a ha
  exact boundary_valid_of_pos o (shift_nonneg o (fun k => (mul_pos (hv k) hτ).le)
    (mul_pos (hv o) hT).le) hr hT ha.1 ha.2.1 ha.2.2

private theorem draw_valid (hv : ∀ i, 0 < v i) (hr : 0 < r) (hτ : 0 < τ) (hT : 0 < T)
    (a : Draw) (ha : 0 < a.1) (hu : 0 < a.2.1) (hw : 0 < a.2.2.1)
    (hω : PosClocks a.2.2.2.2) (n : ℕ) : Valid (draw b o v r τ T (width τ n) a) := by
  have hs (i : Leaves) : 0 ≤ resolvedTips b o v r τ T (width τ n) a.1 i := by
    have hi := hv i
    have hp := width_pos hτ n
    have hd := sub_pos.mpr (width_lt hτ n)
    dsimp only [resolvedTips]
    split_ifs <;> positivity
  dsimp only [draw]
  split
  next h =>
    exact finish_valid _ _ hs (mul_pos hr (sub_pos.mpr h)).le hr hT.le hw hω
  next =>
    exact boundary_valid_of_pos o hs hr hT hu hw hω

/-- A genealogy on the entire source space. The clipping is inactive on
positive clocks at positive rates and population durations. -/
def gene (g : Raw) : Gene where
  split := g.1
  tips i := max (g.2.1 i) 0
  edge := if 0 < g.2.2 then g.2.2 else 1
  tips_nonneg _ := le_max_right _ _
  edge_pos := by split <;> positivity

/-- The genealogy on the resolution with cherry width `width τ n`. -/
def sample (b : Bool) (o : Leaves) (v : Leaves → ℝ) (r τ T : ℝ) : Sample Draw where
  gene n a := gene (draw b o v r τ T (width τ n) a)
  measurable_split _ := (measurable_draw b o v r τ T _).fst
  measurable_tips _ := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp (measurable_draw b o v r τ T _).snd.fst).max measurable_const
  measurable_edge n :=
    let hm := (measurable_draw b o v r τ T (width τ n)).snd.snd
    Measurable.ite (measurableSet_lt measurable_const hm) hm measurable_const

private theorem gene_exact {g : Raw} (hg : Valid g) :
    ((gene g).split, (gene g).tips, (gene g).edge) = g := by
  exact Prod.ext rfl (Prod.ext (funext fun i => max_eq_left (hg.1 i)) (ite_eq_left hg.2))

/-- Simultaneous agreement at every width on a common event of probability one. -/
theorem sample_exact (hv : ∀ i, 0 < v i) (hr : 0 < r) (hτ : 0 < τ) (hT : 0 < T) :
    ∀ᵐ a ∂law, ∀ n,
      let g := (sample b o v r τ T).gene n a
      (g.split, g.tips, g.edge) = draw b o v r τ T (width τ n) a := by
  unfold law
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pos_expMeasure 1),
    Measure.quasiMeasurePreserving_snd.ae trial_pos] with a ha hw
  exact fun n => gene_exact (draw_valid b o v r τ T hv hr hτ hT a ha hw.1 hw.2.1 hw.2.2 n)

/-- The terminal lengths translate the pendants and leave the split and
the internal length unchanged. -/
theorem boundary_eq_attach (o : Leaves) (s : Leaves → ℝ) (r T : ℝ) (a : Trial) :
    boundary o s r T a = attach (boundary o 0 r T a) s 0 := by
  dsimp only [boundary, finish]
  split_ifs <;> simp [attach, ingroup, shift, funext_iff, add_assoc]

private theorem resolvedTips_limit {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n => resolvedTips b o v r τ T (width τ n) z) atTop (𝓝 (tips o v τ T)) := by
  have hc : Continuous fun h => resolvedTips b o v r τ T h z := by
    refine continuous_pi fun i => ?_
    dsimp only [resolvedTips]
    split_ifs <;> fun_prop
  have h0 : resolvedTips b o v r τ T 0 z = tips o v τ T := by
    funext i
    by_cases hi : i = o
    · simp [resolvedTips, tips, shift, hi, mul_add]
    · simp [resolvedTips, tips, shift, hi, min_eq_right hz.le]
  rw [← h0]
  exact (hc.tendsto 0).comp (width_limit τ)

private theorem draw_limit (D : Contrast)
    (hc : ∀ q, Continuous fun p : (Leaves → ℝ) × ℝ => D q p.1 p.2)
    (a : Draw) (ha : 0 < a.1) :
    Tendsto (fun n => evaluate D (draw b o v r τ T (width τ n) a)) atTop
      (𝓝 (evaluate D (boundary o (tips o v τ T) r T a.2))) := by
  have hb : Continuous fun s => evaluate D (boundary o s r T a.2) := by
    conv =>
      arg 1
      ext s
      rw [boundary_eq_attach]
    let g := boundary o 0 r T a.2
    exact (hc g.1).comp ((continuous_id.add continuous_const).prodMk continuous_const)
  refine ((hb.tendsto _).comp (resolvedTips_limit b o v r τ T ha)).congr' ?_
  filter_upwards [(width_limit τ).eventually (gt_mem_nhds ha)] with n hn
  dsimp only [Function.comp_apply, draw]
  rw [ite_eq_right (not_lt.mpr hn.le)]
  rfl

private theorem average_eq (D : Contrast) :
    average D o v r τ T =
      ∫ a, evaluate D (boundary o (tips o v τ T) r T a.2) ∂law := by
  unfold law average
  rw [integral_fun_snd (fun a => evaluate D (boundary o (tips o v τ T) r T a))]
  simp

/-- Almost surely the cherry clock exceeds every sufficiently small width.
Bounded convergence gives the same limiting mean for either resolution. Paper `lem:boundary`. -/
theorem mean_limit {α : Type*} [Fintype α] [DecidableEq α] {π : α → ℝ} {Q : Matrix α α ℝ}
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1) (hQ : IsRateMatrix Q) (W : Pattern α → ℝ)
    (hv : ∀ i, 0 < v i) (hr : 0 < r) (hτ : 0 < τ) (hT : 0 < T) :
    Tendsto ((sample b o v r τ T).mean law (patternMean π Q W)) atTop
      (𝓝 (average (patternMean π Q W) o v r τ T)) := by
  rw [average_eq]
  let G := sample b o v r τ T
  refine tendsto_integral_of_dominated_convergence (fun _ => ∑ z, |W z|)
    (fun n => (measurable_eval _ (pattern_continuous π Q W) G n).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun a => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact pattern_bounded hπ hn hQ W _ (G.gene n a).tips_nonneg (G.gene n a).edge_pos.le
  · have hp : ∀ᵐ a ∂law, 0 < a.1 := Measure.quasiMeasurePreserving_fst.ae (ae_pos_expMeasure 1)
    filter_upwards [hp, sample_exact b o v r τ T hv hr hτ hT] with a ha he
    refine (draw_limit b o v r τ T _ (pattern_continuous π Q W) a ha).congr' ?_
    refine Eventually.of_forall fun n => ?_
    dsimp only
    rw [← he n]
    rfl

end CasterGTR.History
