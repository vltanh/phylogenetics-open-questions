import UltrametricGaussian.Defs

open MeasureTheory Set Function Filter
open scoped BigOperators

open UltrametricGaussian
namespace UltrametricGaussianChallenge

theorem threePoint_contrast (x y z : ℝ) :
    ThreePoint x y z ↔ ContrastRays (x-z) (y-z) := by
  unfold ThreePoint ContrastRays
  constructor
  · rintro (⟨h, hz⟩ | ⟨h, hy⟩ | ⟨h, hx⟩)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨h, hx⟩)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩

theorem gapScore_nonnegative (x y z a b c : ℝ) :
    0 ≤ gapScore x y z a b c := by
  exact le_max_left _ _

theorem gapScore_translation (x y z a b c h : ℝ) :
    gapScore (x+h) (y+h) (z+h) a b c = gapScore x y z a b c := by
  simp [gapScore]

theorem gapScore_max1 (x y z a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hy : y ≤ x) (hz : z ≤ x) :
    gapScore x y z a b c = min ((x-y)/a) ((x-z)/b) := by
  have h1 : 0 ≤ min ((x-y)/a) ((x-z)/b) :=
    le_min (div_nonneg (sub_nonneg.mpr hy) ha.le) (div_nonneg (sub_nonneg.mpr hz) hb.le)
  have h2 : min ((y-x)/a) ((y-z)/c) ≤ 0 :=
    (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) ha.le)
  have h3 : min ((z-x)/b) ((z-y)/c) ≤ 0 :=
    (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hb.le)
  rw [gapScore, max_eq_left ((max_le h2 h3).trans h1), max_eq_right h1]

theorem gapScore_max2 (x y z a b c : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hx : x ≤ y) (hz : z ≤ y) :
    gapScore x y z a b c = min ((y-x)/a) ((y-z)/c) := by
  have h1 : min ((x-y)/a) ((x-z)/b) ≤ 0 :=
    (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) ha.le)
  have h2 : 0 ≤ min ((y-x)/a) ((y-z)/c) :=
    le_min (div_nonneg (sub_nonneg.mpr hx) ha.le) (div_nonneg (sub_nonneg.mpr hz) hc.le)
  have h3 : min ((z-x)/b) ((z-y)/c) ≤ 0 :=
    (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hc.le)
  rw [gapScore, max_eq_left (h3.trans h2), max_eq_right (h1.trans h2), max_eq_right h2]

theorem gapScore_max3 (x y z a b c : ℝ)
    (hb : 0 < b) (hc : 0 < c) (hx : x ≤ z) (hy : y ≤ z) :
    gapScore x y z a b c = min ((z-x)/b) ((z-y)/c) := by
  have h1 : min ((x-y)/a) ((x-z)/b) ≤ 0 :=
    (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hb.le)
  have h2 : min ((y-x)/a) ((y-z)/c) ≤ 0 :=
    (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hc.le)
  have h3 : 0 ≤ min ((z-x)/b) ((z-y)/c) :=
    le_min (div_nonneg (sub_nonneg.mpr hx) hb.le) (div_nonneg (sub_nonneg.mpr hy) hc.le)
  rw [gapScore, max_eq_right (h2.trans h3), max_eq_right (h1.trans h3), max_eq_right h3]

theorem gapScore_exceed (x y z a b c r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr : 0 ≤ r) :
    r < gapScore x y z a b c ↔
      exceed1 x y z a b r ∨ exceed2 x y z a c r ∨ exceed3 x y z b c r := by
  simp only [gapScore, lt_max_iff, lt_min_iff, not_lt_of_ge hr, false_or,
    lt_div_iff₀ ha, lt_div_iff₀ hb, lt_div_iff₀ hc, exceed1, exceed2, exceed3]

theorem exceed12_disjoint (x y z a b c r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    ¬ (exceed1 x y z a b r ∧ exceed2 x y z a c r) := by
  rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
  have := mul_nonneg hr ha
  linarith

theorem exceed13_disjoint (x y z a b c r : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    ¬ (exceed1 x y z a b r ∧ exceed3 x y z b c r) := by
  rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
  have := mul_nonneg hr hb
  linarith

theorem exceed23_disjoint (x y z a b c r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    ¬ (exceed2 x y z a c r ∧ exceed3 x y z b c r) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  have := mul_nonneg hr hc
  linarith

/-- A measure identity on the original observed coordinates. Applying the Gaussian
    linear-image law turns its three terms into bivariate normal tail probabilities. -/
theorem gapScore_tail_partition {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (x y z : Ω → ℝ)
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z)
    (a b c r : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr : 0 ≤ r) :
    ν.real {w | r < gapScore (x w) (y w) (z w) a b c} =
      ν.real {w | exceed1 (x w) (y w) (z w) a b r} +
      ν.real {w | exceed2 (x w) (y w) (z w) a c r} +
      ν.real {w | exceed3 (x w) (y w) (z w) b c r} := by
  let A : Set Ω := {w | exceed1 (x w) (y w) (z w) a b r}
  let B : Set Ω := {w | exceed2 (x w) (y w) (z w) a c r}
  let C : Set Ω := {w | exceed3 (x w) (y w) (z w) b c r}
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const (hy.sub hx)).inter
      (measurableSet_lt measurable_const (hy.sub hz))
  have hC : MeasurableSet C :=
    (measurableSet_lt measurable_const (hz.sub hx)).inter
      (measurableSet_lt measurable_const (hz.sub hy))
  have hBC : Disjoint B C := Set.disjoint_left.mpr (by
    intro w hwB hwC
    exact exceed23_disjoint (x w) (y w) (z w) a b c r hc.le hr ⟨hwB, hwC⟩)
  have hABC : Disjoint A (B ∪ C) := Set.disjoint_left.mpr (by
    intro w hwA hw
    rcases hw with hwB | hwC
    · exact exceed12_disjoint (x w) (y w) (z w) a b c r ha.le hr ⟨hwA, hwB⟩
    · exact exceed13_disjoint (x w) (y w) (z w) a b c r hb.le hr ⟨hwA, hwC⟩)
  have hset : {w | r < gapScore (x w) (y w) (z w) a b c} = A ∪ (B ∪ C) := by
    ext w
    exact gapScore_exceed (x w) (y w) (z w) a b c r ha hb hc hr
  rw [hset, measureReal_union hABC (hB.union hC), measureReal_union hBC hC]
  dsimp [A, B, C]
  ring

theorem gapScore_zero_iff (x y z a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    gapScore x y z a b c = 0 ↔ ThreePoint x y z := by
  have hp := gapScore_exceed x y z a b c 0 ha hb hc (by norm_num)
  simp only [exceed1, exceed2, exceed3, zero_mul, sub_pos] at hp
  have hn := gapScore_nonnegative x y z a b c
  unfold ThreePoint
  constructor
  · intro he
    have hnot : ¬ ((y < x ∧ z < x) ∨ (x < y ∧ z < y) ∨ (x < z ∧ y < z)) := by
      intro h
      have := hp.mpr h
      linarith
    rcases le_total x y with hxy | hyx
    · rcases le_total y z with hyz | hzy
      · by_cases hyz' : y = z
        · exact Or.inr (Or.inr ⟨hyz', hxy⟩)
        · exact (hnot (Or.inr (Or.inr ⟨lt_of_le_of_lt hxy (lt_of_le_of_ne hyz hyz'),
            lt_of_le_of_ne hyz hyz'⟩))).elim
      · by_cases hxy' : x = y
        · exact Or.inl ⟨hxy', by linarith⟩
        · by_cases hzy' : z = y
          · exact Or.inr (Or.inr ⟨hzy'.symm, hxy⟩)
          · exact (hnot (Or.inr (Or.inl ⟨lt_of_le_of_ne hxy hxy',
              lt_of_le_of_ne hzy hzy'⟩))).elim
    · rcases le_total x z with hxz | hzx
      · by_cases hxz' : x = z
        · exact Or.inr (Or.inl ⟨hxz', hyx⟩)
        · exact (hnot (Or.inr (Or.inr ⟨lt_of_le_of_ne hxz hxz',
            lt_of_le_of_lt hyx (lt_of_le_of_ne hxz hxz')⟩))).elim
      · by_cases hyx' : y = x
        · exact Or.inl ⟨hyx'.symm, hzx⟩
        · by_cases hzx' : z = x
          · exact Or.inr (Or.inl ⟨hzx'.symm, hyx⟩)
          · exact (hnot (Or.inl ⟨lt_of_le_of_ne hyx hyx',
              lt_of_le_of_ne hzx hzx'⟩)).elim
  · rintro (⟨he, hle⟩ | ⟨he, hle⟩ | ⟨he, hle⟩)
    all_goals
      apply le_antisymm _ hn
      apply le_of_not_gt
      intro hpos
      rcases hp.mp hpos with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> linarith

theorem qnorm_complete1 (a b c x y t : ℝ) (hc : c ≠ 0)
    (hd : a*c-b^2 ≠ 0) :
    qnorm a b c (x+t) y = y^2/c + c/(a*c-b^2) * (t+x-b*y/c)^2 := by
  unfold qnorm
  apply (div_eq_iff hd).mpr
  rw [add_mul, mul_right_comm (_ / (a*c-b^2)) _ (a*c-b^2), div_mul_cancel₀ _ hd]
  field_simp [hc]
  <;> ring

theorem qnorm_complete2 (a b c x y t : ℝ) (ha : a ≠ 0)
    (hd : a*c-b^2 ≠ 0) :
    qnorm a b c x (y+t) = x^2/a + a/(a*c-b^2) * (t+y-b*x/a)^2 := by
  unfold qnorm
  apply (div_eq_iff hd).mpr
  rw [add_mul, mul_right_comm (_ / (a*c-b^2)) _ (a*c-b^2), div_mul_cancel₀ _ hd]
  field_simp [ha]
  <;> ring

theorem qnorm_complete3 (a b c x y t : ℝ) (hs : a+c-2*b ≠ 0)
    (hd : a*c-b^2 ≠ 0) :
    qnorm a b c (x-t) (y-t) = (x-y)^2/(a+c-2*b) +
      (a+c-2*b)/(a*c-b^2) * (t-((c-b)*x+(a-b)*y)/(a+c-2*b))^2 := by
  unfold qnorm
  apply (div_eq_iff hd).mpr
  rw [add_mul, mul_right_comm (_ / (a*c-b^2)) _ (a*c-b^2), div_mul_cancel₀ _ hd]
  field_simp [hs]
  <;> ring

theorem clamp_nonnegative (s : ℝ) : 0 ≤ clamp s := by
  exact le_max_left _ _

theorem clamp_minimizes_square (s t : ℝ) (ht : 0 ≤ t) :
    (clamp s-s)^2 ≤ (t-s)^2 := by
  by_cases hs : 0 ≤ s
  · simpa only [clamp, max_eq_right hs, sub_self, zero_pow (by decide : 2 ≠ 0)]
      using sq_nonneg (t-s)
  · have hs' : s ≤ 0 := le_of_not_ge hs
    rw [clamp, max_eq_left hs']
    nlinarith [sq_nonneg t, mul_nonpos_of_nonneg_of_nonpos ht hs']

theorem covariance_gram_identity (a b c : ℝ) :
    4*a^2*b^2-(a^2+b^2-c^2)^2 = ((a+b)^2-c^2)*(c^2-(a-b)^2) := by
  ring

/-- The sharpness regime is an actual pointwise limit of the observed statistic. -/
theorem resolved_gap_limit (z1 z2 z3 a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun t : ℝ => gapScore (z1-t) z2 z3 a b c) atTop
      (nhds (|z2-z3|/c)) := by
  apply tendsto_const_nhds.congr'
  apply Filter.eventually_atTop.mpr
  rcases le_total z3 z2 with h32 | h23
  · refine ⟨max (z1-z2) (z1-z2+a*((z2-z3)/c)), ?_⟩
    intro t ht
    have ht1 := (le_max_left (z1-z2) (z1-z2+a*((z2-z3)/c))).trans ht
    have ht2 := (le_max_right (z1-z2) (z1-z2+a*((z2-z3)/c))).trans ht
    have hbound : (z2-z3)/c ≤ (z2-(z1-t))/a := by
      apply (le_div_iff₀ ha).mpr
      nlinarith
    dsimp only
    rw [gapScore_max2 (z1-t) z2 z3 a b c ha hc (by linarith) h32,
      min_eq_right hbound, abs_of_nonneg (sub_nonneg.mpr h32)]
  · refine ⟨max (z1-z3) (z1-z3+b*((z3-z2)/c)), ?_⟩
    intro t ht
    have ht1 := (le_max_left (z1-z3) (z1-z3+b*((z3-z2)/c))).trans ht
    have ht2 := (le_max_right (z1-z3) (z1-z3+b*((z3-z2)/c))).trans ht
    have hbound : (z3-z2)/c ≤ (z3-(z1-t))/b := by
      apply (le_div_iff₀ hb).mpr
      nlinarith
    dsimp only
    rw [gapScore_max3 (z1-t) z2 z3 a b c hb hc (by linarith) h23,
      min_eq_right hbound, abs_of_nonpos (sub_nonpos.mpr h23)]
    congr 1
    ring

/-- Exact nearest-boundary certificate for every finite-dimensional polyhedral cell.
    The conclusion gives both a universal distance lower bound and an attaining point. -/
theorem polyhedral_boundary_minimum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {I : Type*} (n : I → E) (b : I → ℝ)
    (x : E) (r : ℝ) (j : I) (hr : 0 ≤ r)
    (hn : ∀ i, ‖n i‖ = 1)
    (hslack : ∀ i, r ≤ b i-inner ℝ (n i) x)
    (hj : r = b j-inner ℝ (n j) x) :
    (∀ z ∈ outsideCell n b, r ≤ dist x z) ∧
      dist x (x+r • n j) = r ∧
      (∀ i, inner ℝ (n i) (x+r • n j) ≤ b i) ∧
      inner ℝ (n j) (x+r • n j) = b j := by
  constructor
  · intro z hz
    rcases hz with ⟨i, hi⟩
    calc
      r ≤ b i-inner ℝ (n i) x := hslack i
      _ ≤ inner ℝ (n i) z-inner ℝ (n i) x := sub_le_sub_right hi _
      _ = inner ℝ (n i) (z-x) := (inner_sub_right _ _ _).symm
      _ ≤ ‖z-x‖ := by simpa [hn i] using real_inner_le_norm (n i) (z-x)
      _ = dist x z := by rw [dist_eq_norm, norm_sub_rev]
  constructor
  · rw [dist_eq_norm]
    have hsub : x-(x+r • n j) = -(r • n j) := by abel
    rw [hsub, norm_neg, norm_smul, hn j, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
  constructor
  · intro i
    have hinner : inner ℝ (n i) (n j) ≤ (1 : ℝ) := by
      simpa [hn i, hn j] using real_inner_le_norm (n i) (n j)
    have hmul := mul_le_mul_of_nonneg_left hinner hr
    rw [inner_add_right, inner_smul_right]
    nlinarith [hslack i]
  · rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hn j]
    nlinarith

/-- The genuinely proved scalar ingredient of Gaussian convex-cell calibration. -/
theorem convex_halfmass (g : ℝ → ℝ) (hg : ConvexOn ℝ (Icc 0 (1/2 : ℝ)) g)
    (hg0 : g 0 = 0) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    g p ≤ 2*p*g (1/2) := by
  obtain ⟨_, hconv⟩ := hg
  have h := hconv (show (0 : ℝ) ∈ Icc 0 (1/2 : ℝ) by norm_num)
    (show (1/2 : ℝ) ∈ Icc 0 (1/2 : ℝ) by norm_num)
    (a := 1-2*p) (b := 2*p) (by linarith) (by linarith) (by ring)
  have hc : (2*p)*(1/2) = p := by ring
  simpa only [smul_eq_mul, hc, hg0, mul_zero, zero_add] using h

/-- A finite measure theorem, specialized in the paper using Borell's erosion inequality.
    hE is the standard one-cell isoperimetric input, not the asserted partition bound. -/
theorem finite_cell_transfer {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (A E : I → Set Ω)
    (hd : Pairwise (Disjoint on A)) (hm : ∀ i, MeasurableSet (A i))
    (hhalf : ∀ i, ν.real (A i) ≤ 1/2)
    (g : ℝ → ℝ) (hg : ConvexOn ℝ (Icc 0 (1/2 : ℝ)) g)
    (hg0 : g 0 = 0) (hgpos : 0 ≤ g (1/2))
    (hE : ∀ i, ν.real (E i) ≤ g (ν.real (A i))) :
    ν.real (⋃ i, E i) ≤ 2*g (1/2) := by
  have hsum : ∑ i, ν.real (A i) ≤ (1 : ℝ) := by
    rw [← measureReal_iUnion_fintype hd hm]
    simpa [Measure.real] using
      (measureReal_mono (μ := ν) (subset_univ (⋃ i, A i)))
  calc
    ν.real (⋃ i, E i) ≤ ∑ i, ν.real (E i) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ i, 2*ν.real (A i)*g (1/2) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (hE i).trans (convex_halfmass g hg hg0 _ measureReal_nonneg (hhalf i))
    _ = 2*g (1/2) * ∑ i, ν.real (A i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ 2*g (1/2) := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*g (1/2) by positivity))

/-- A finite-cover bound: any valid simple-null tails with a shift Lipschitz bound
    admit a fully controlled grid envelope. -/
theorem finite_grid_envelope (f : ℝ → ℝ) (S : Set ℝ) (G : Finset ℝ)
    (L h M : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ S, ∀ s ∈ G, f t ≤ f s + L*|t-s|)
    (hcover : ∀ t ∈ S, ∃ s ∈ G, |t-s| ≤ h)
    (hgrid : ∀ s ∈ G, f s ≤ M) :
    ∀ t ∈ S, f t ≤ M+L*h := by
  intro t ht
  rcases hcover t ht with ⟨s, hs, hts⟩
  calc
    f t ≤ f s+L*|t-s| := hlip t ht s hs
    _ ≤ M+L*h := add_le_add (hgrid s hs) (mul_le_mul_of_nonneg_left hts hL)

theorem confidence_interval_contains (x t z : ℝ) (ht : 0 ≤ t)
    (h : |x-t| ≤ z) : max 0 (x-z) ≤ t ∧ t ≤ x+z := by
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  constructor
  · exact max_le ht (by linarith)
  · linarith

/-- The classical Berger--Boos combination, proved for an actual probability measure.
    All dependence between the confidence event and the statistic is allowed. -/
theorem confidence_envelope_valid {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (good : Set Ω)
    (p envelope : Ω → ℝ) (alpha beta : ℝ) (ha : alpha < 1)
    (hbad : ν.real goodᶜ ≤ beta)
    (hsimple : ν.real {w | p w ≤ alpha-beta} ≤ alpha-beta)
    (hdom : ∀ w ∈ good, p w ≤ envelope w) :
    ν.real {w | boundedPValue beta (envelope w) ≤ alpha} ≤ alpha := by
  have hsub : {w | boundedPValue beta (envelope w) ≤ alpha} ⊆
      goodᶜ ∪ {w | p w ≤ alpha-beta} := by
    intro w hw
    change min 1 (beta+envelope w) ≤ alpha at hw
    by_cases hgood : w ∈ good
    · right
      have hsum : beta+envelope w ≤ alpha := by
        rcases (min_le_iff).mp hw with h | h
        · linarith
        · exact h
      have := hdom w hgood
      change p w ≤ alpha-beta
      linarith
    · exact Or.inl hgood
  calc
    ν.real {w | boundedPValue beta (envelope w) ≤ alpha} ≤
      ν.real (goodᶜ ∪ {w | p w ≤ alpha-beta}) := measureReal_mono hsub
    _ ≤ ν.real goodᶜ + ν.real {w | p w ≤ alpha-beta} := measureReal_union_le _ _
    _ ≤ alpha := by linarith

/-- Three mismatch probabilities in terms of the uniquely matching pairs. -/
theorem site_null (h x y z : ℝ) :
    ThreePoint (h-x) (h-y) (h-z) ↔
      (x = y ∧ x ≤ z) ∨ (x = z ∧ x ≤ y) ∨ (y = z ∧ y ≤ x) := by
  unfold ThreePoint
  constructor <;> intro hp <;> rcases hp with h | h | h
  · left; constructor <;> linarith
  · right; left; constructor <;> linarith
  · right; right; constructor <;> linarith
  · left; constructor <;> linarith
  · right; left; constructor <;> linarith
  · right; right; constructor <;> linarith

/-- The minimum standardized count gap uses the second smallest count. -/
theorem nearest_count (x y z : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ z) :
    (y-x)^2 * (z+x) ≤ (z-x)^2 * (y+x) := by
  have h : 0 ≤ (z-y)*((y-x)*(z-x) + 2*x*((y-x)+(z-x))) :=
    mul_nonneg (sub_nonneg.mpr hz)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (hy.trans hz)))
        (mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr hy)
          (sub_nonneg.mpr (hy.trans hz)))))
  linarith

/-- The categorical law is a mixture of a forced type and the uniform law. -/
theorem forced_mixture (x : ℝ) (h : 1/3 ≤ x) (hu : x ≤ 1) :
    0 ≤ (3*x-1)/2 ∧ (3*x-1)/2 ≤ 1 ∧
    (3*x-1)/2 + (1-(3*x-1)/2)/3 = x ∧
    (1-(3*x-1)/2)/3 = (1-x)/2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- A tail bound for each forced-count stratum transfers to every mixing law. -/
theorem mixture_bound {ι : Type*} (s : Finset ι) (w c : ι → ℝ)
    (p : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hc : ∀ i ∈ s, c i ≤ p) : ∑ i ∈ s, w i * c i ≤ p := by
  calc
    _ ≤ ∑ i ∈ s, w i * p := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hc i hi) (hw i hi)
    _ = p := by rw [← Finset.sum_mul, hs, one_mul]

/-- Maximizing inclusive tails controls size, even when there are ties. -/
theorem discrete_valid {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (T p : Ω → ℝ)
    (h : ∀ x, ν.real {y | T x ≤ T y} ≤ p x) (α : ℝ) (ha : 0 ≤ α) :
    ν.real {x | p x ≤ α} ≤ α := by
  classical
  let A := Finset.univ.filter fun x => p x ≤ α
  by_cases hn : A.Nonempty
  · obtain ⟨x, hx, hx'⟩ := Finset.exists_min_image A T hn
    have sub : {y | p y ≤ α} ⊆ {y | T x ≤ T y} := by
      intro y hy
      exact hx' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
    exact (measureReal_mono sub).trans ((h x).trans (Finset.mem_filter.mp hx).2)
  · have he : {x | p x ≤ α} = (∅ : Set Ω) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hn ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
    simpa [he] using ha

end UltrametricGaussianChallenge
