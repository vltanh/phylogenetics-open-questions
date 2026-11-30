import RatioCrossings.Defs

noncomputable section
open Set Filter
open scoped Topology

namespace RatioCrossings

/-! Generic real-variable lemmas. No shape property of the transport map is
assumed here; the application must prove its derivative and shape hypotheses. -/

private theorem fence_zero {f df : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (df x) x)
    (hdown : ∀ x ∈ Icc a b, f x = 0 → df x < 0)
    (ha : f a ≤ 0) : ∀ x ∈ Icc a b, f x ≤ 0 := by
  have hc : ContinuousOn f (Icc a b) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hb := image_le_of_deriv_right_lt_deriv_boundary
    (B := fun _ : ℝ => (0 : ℝ)) (B' := fun _ => (0 : ℝ)) hc
    (fun x hx => (hd x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
    ha (fun x => hasDerivAt_const x (0 : ℝ))
    (fun x hx hz => hdown x ⟨hx.1, hx.2.le⟩ hz)
  exact fun x hx => hb hx

private theorem deriv_nonneg_at_right_zero {f : ℝ → ℝ} {a b d : ℝ}
    (hab : a < b) (hd : HasDerivAt f d b) (hb : f b = 0)
    (hn : ∀ x ∈ Icc a b, f x ≤ 0) : 0 ≤ d := by
  have ht : Tendsto (slope f b) (𝓝[<] b) (𝓝 d) :=
    hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE b)
  apply ge_of_tendsto ht
  have ha : ∀ᶠ x in 𝓝[<] b, a < x :=
    (eventually_gt_nhds hab).filter_mono nhdsWithin_le_nhds
  filter_upwards [ha, self_mem_nhdsWithin] with x hax hxb
  have hxb' : x < b := hxb
  have hfx := hn x ⟨hax.le, hxb'.le⟩
  rw [slope_def_field, hb, sub_zero]
  exact div_nonneg_of_nonpos_of_nonpos hfx (sub_nonpos.mpr hxb'.le)

/-- A differentiable function whose derivative is negative at every zero has
at most one zero on an interval. The derivative need not be negative elsewhere. -/
theorem downward_zero_unique {f df : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hd : ∀ x ∈ I, HasDerivAt f (df x) x)
    (hdown : ∀ x ∈ I, f x = 0 → df x < 0)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hfx : f x = 0) (hfy : f y = 0) :
    x = y := by
  have impossible : ∀ a ∈ I, ∀ b ∈ I, a < b → f a = 0 → f b = 0 → False := by
    intro a ha b hb hab hfa hfb
    have hs : Icc a b ⊆ I := hI.ordConnected.out ha hb
    have hn := fence_zero (fun t ht => hd t (hs ht))
      (fun t ht hz => hdown t (hs ht) hz) hfa.le
    have hnonneg := deriv_nonneg_at_right_zero hab (hd b hb) hfb hn
    exact (not_lt_of_ge hnonneg) (hdown b hb hfb)
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact False.elim (impossible x hx y hy hxy hfx hfy)
  · exact hxy
  · exact False.elim (impossible y hy x hx hyx hfy hfx)

/-- The unique zero in the preceding lemma has a strict positive/negative
sign pattern, including when the interval is unbounded. -/
theorem downward_zero_signs {f df : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hd : ∀ x ∈ I, HasDerivAt f (df x) x)
    (hdown : ∀ x ∈ I, f x = 0 → df x < 0)
    {z : ℝ} (hz : z ∈ I) (hfz : f z = 0) :
    (∀ x ∈ I, x < z → 0 < f x) ∧ (∀ x ∈ I, z < x → f x < 0) := by
  constructor
  · intro x hx hxz
    by_contra h
    have hfx : f x ≤ 0 := le_of_not_gt h
    have hs : Icc x z ⊆ I := hI.ordConnected.out hx hz
    have hn := fence_zero (fun t ht => hd t (hs ht))
      (fun t ht heq => hdown t (hs ht) heq) hfx
    have hnonneg := deriv_nonneg_at_right_zero hxz (hd z hz) hfz hn
    exact (not_lt_of_ge hnonneg) (hdown z hz hfz)
  · intro x hx hzx
    have hs : Icc z x ⊆ I := hI.ordConnected.out hz hx
    have hn := fence_zero (fun t ht => hd t (hs ht))
      (fun t ht heq => hdown t (hs ht) heq) hfz.le
    have hle : f x ≤ 0 := hn x ⟨hzx.le, le_rfl⟩
    have hne : f x ≠ 0 := by
      intro heq
      have he := downward_zero_unique hI hd hdown hx hz heq hfz
      exact (ne_of_gt hzx) he
    exact lt_of_le_of_ne hle hne

/-- Scaling the argument of a strictly unimodal function produces exactly one
crossing. The crossing lies strictly between p/B and p. -/
theorem dilation_crossing_with_signs {E : ℝ → ℝ} {p B : ℝ}
    (hshape : StrictUnimodal E p) (hc : ContinuousOn E (Ioi 0)) (hB : 1 < B) :
    ∃ c : ℝ, p / B < c ∧ c < p ∧ E c = E (B * c) ∧
      (∀ x : ℝ, 0 < x → x < c → E x < E (B * x)) ∧
      (∀ x : ℝ, c < x → E (B * x) < E x) := by
  rcases hshape with ⟨hp, hinc, hdec⟩
  have hBpos : 0 < B := by linarith
  have hBne : B ≠ 0 := ne_of_gt hBpos
  let q := p / B
  let D : ℝ → ℝ := fun x => E x - E (B * x)
  have hqpos : 0 < q := div_pos hp hBpos
  have hBq : B * q = p := by dsimp [q]; field_simp
  have hqp : q < p := by
    dsimp [q]
    apply (div_lt_iff₀ hBpos).mpr
    nlinarith
  have hleft : ∀ x : ℝ, 0 < x → x ≤ q → D x < 0 := by
    intro x hx hxq
    have hxp : x ≤ p := hxq.trans hqp.le
    have hBxp : B * x ≤ p := by
      have hh := mul_le_mul_of_nonneg_left hxq hBpos.le
      rwa [hBq] at hh
    have hxBx : x < B * x := by nlinarith
    have hh := hinc ⟨hx, hxp⟩ ⟨mul_pos hBpos hx, hBxp⟩ hxBx
    exact sub_neg.mpr hh
  have hright : ∀ x : ℝ, p ≤ x → 0 < D x := by
    intro x hpx
    have hx : 0 < x := hp.trans_le hpx
    have hxBx : x < B * x := by nlinarith
    have hh := hdec hpx (hpx.trans hxBx.le) hxBx
    exact sub_pos.mpr hh
  have hmiddle : StrictMonoOn D (Icc q p) := by
    intro x hx y hy hxy
    have hxpos := hqpos.trans_le hx.1
    have hypos := hqpos.trans_le hy.1
    have hExy := hinc ⟨hxpos, hx.2⟩ ⟨hypos, hy.2⟩ hxy
    have hpx : p ≤ B * x := by
      have hh := mul_le_mul_of_nonneg_left hx.1 hBpos.le
      rwa [hBq] at hh
    have hpy : p ≤ B * y := by
      have hh := mul_le_mul_of_nonneg_left hy.1 hBpos.le
      rwa [hBq] at hh
    have hEB := hdec hpx hpy (mul_lt_mul_of_pos_left hxy hBpos)
    dsimp [D]
    linarith
  have hDc : ContinuousOn D (Icc q p) := by
    have hfirst : ContinuousOn E (Icc q p) :=
      hc.mono (fun x hx => hqpos.trans_le hx.1)
    have hsecond : ContinuousOn (fun x => E (B * x)) (Icc q p) :=
      hc.comp (continuous_const.mul continuous_id).continuousOn
        (fun x hx => mul_pos hBpos (hqpos.trans_le hx.1))
    exact hfirst.sub hsecond
  have hDq : D q < 0 := hleft q hqpos le_rfl
  have hDp : 0 < D p := hright p le_rfl
  obtain ⟨c, hcmem, hczero⟩ :=
    intermediate_value_Icc hqp.le hDc ⟨hDq.le, hDp.le⟩
  have hqc : q < c := by
    by_contra hn
    have he : c = q := le_antisymm (le_of_not_gt hn) hcmem.1
    subst c
    linarith
  have hcp : c < p := by
    by_contra hn
    have he : c = p := le_antisymm hcmem.2 (le_of_not_gt hn)
    subst c
    linarith
  have heq : E c = E (B * c) := sub_eq_zero.mp hczero
  refine ⟨c, hqc, hcp, heq, ?_, ?_⟩
  · intro x hx hxc
    have hn : D x < 0 := by
      by_cases hxq : x ≤ q
      · exact hleft x hx hxq
      · have hm := hmiddle ⟨(lt_of_not_ge hxq).le, hxc.le.trans hcmem.2⟩ hcmem hxc
        linarith
    exact sub_neg.mp hn
  · intro x hcx
    have hn : 0 < D x := by
      by_cases hpx : p ≤ x
      · exact hright x hpx
      · have hm := hmiddle hcmem
          ⟨hcmem.1.trans hcx.le, (lt_of_not_ge hpx).le⟩ hcx
        linarith
    exact sub_pos.mp hn

theorem dilation_crossing {E : ℝ → ℝ} {p B : ℝ}
    (hshape : StrictUnimodal E p) (hc : ContinuousOn E (Ioi 0)) (hB : 1 < B) :
    ∃! x : ℝ, 0 < x ∧ E x = E (B * x) := by
  have hp := hshape.1
  obtain ⟨c, hqc, hcp, heq, hleft, hright⟩ :=
    dilation_crossing_with_signs hshape hc hB
  have hcpos : 0 < c := (div_pos hp (by linarith : 0 < B)).trans hqc
  refine ⟨c, ⟨hcpos, heq⟩, ?_⟩
  intro x hx
  rcases lt_trichotomy x c with hxc | hxc | hcx
  · exact False.elim ((ne_of_lt (hleft x hx.1 hxc)) hx.2)
  · exact hxc
  · exact False.elim ((ne_of_lt (hright x hcx)) hx.2.symm)

/-- A strict valley has at most two intersections with any horizontal line,
expressed without an unnecessary finiteness assumption on its level sets. -/
theorem no_three_equal_levels {f : ℝ → ℝ} {p x y z : ℝ}
    (hleft : StrictAntiOn f (Ioc 0 p)) (hright : StrictMonoOn f (Ici p))
    (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hlevel : f x = f y) : f y ≠ f z := by
  by_cases hyp : y ≤ p
  · have hlt := hleft ⟨hx, hxy.le.trans hyp⟩ ⟨hx.trans hxy, hyp⟩ hxy
    exact False.elim ((ne_of_lt hlt) hlevel.symm)
  · have hpy : p ≤ y := (lt_of_not_ge hyp).le
    exact ne_of_lt (hright hpy (hpy.trans hyz.le) hyz)

/-- Exact positive level fibres of a continuous strict valley with a common
unattained limit at both ends. The middle-level witnesses lie on opposite
sides of the minimum, and the final equivalence exhausts the whole fibre. -/
theorem valley_level_fibres {f : ℝ → ℝ} {c L : ℝ}
    (hc : 0 < c) (hf : ContinuousOn f (Ioi 0))
    (hleft : StrictAntiOn f (Ioc 0 c)) (hright : StrictMonoOn f (Ici c))
    (hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L))
    (htop : Tendsto f atTop (𝓝 L))
    (hbelow : ∀ x : ℝ, 0 < x → f x < L) :
    (∀ x : ℝ, 0 < x → f c ≤ f x ∧ (f x = f c ↔ x = c)) ∧
    (∀ y : ℝ, f c < y → y < L →
      ∃ l r : ℝ, 0 < l ∧ l < c ∧ c < r ∧ f l = y ∧ f r = y ∧
        (∀ x : ℝ, 0 < x → (f x = y ↔ x = l ∨ x = r))) ∧
    (∀ y : ℝ, (y < f c ∨ L ≤ y) → ∀ x : ℝ, 0 < x → f x ≠ y) := by
  have hstrict : ∀ x : ℝ, 0 < x → x ≠ c → f c < f x := by
    intro x hx hne
    rcases lt_trichotomy x c with hxc | heq | hcx
    · exact hleft ⟨hx, hxc.le⟩ ⟨hc, le_rfl⟩ hxc
    · exact False.elim (hne heq)
    · exact hright le_rfl hcx.le hcx
  have hmin : ∀ x : ℝ, 0 < x → f c ≤ f x := by
    intro x hx
    by_cases heq : x = c
    · simpa only [heq] using (le_refl (f c))
    · exact (hstrict x hx heq).le
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine ⟨hmin x hx, ?_⟩
    constructor
    · intro heq
      by_contra hne
      exact (ne_of_lt (hstrict x hx hne)) heq.symm
    · intro heq
      simpa only [heq]
  · intro y hcy hyL
    have hnear : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x ∧ x < c ∧ y < f x := by
      have hvalue := hzero.eventually (eventually_gt_nhds hyL)
      have hbound : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < c :=
        (eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hbound, hvalue] with x hx hxc hyx
      exact ⟨hx, hxc, hyx⟩
    obtain ⟨a, ha, hac, hya⟩ := hnear.exists
    have hfar : ∀ᶠ x : ℝ in atTop, c < x ∧ y < f x :=
      (eventually_gt_atTop c).and (htop.eventually (eventually_gt_nhds hyL))
    obtain ⟨b, hcb, hyb⟩ := hfar.exists
    have hcontLeft : ContinuousOn f (Icc a c) :=
      hf.mono (fun x hx => ha.trans_le hx.1)
    have hcontRight : ContinuousOn f (Icc c b) :=
      hf.mono (fun x hx => hc.trans_le hx.1)
    obtain ⟨l, hl, hfl⟩ := intermediate_value_Icc' hac.le hcontLeft ⟨hcy.le, hya.le⟩
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hcb.le hcontRight ⟨hcy.le, hyb.le⟩
    have hlpos : 0 < l := ha.trans_le hl.1
    have hlc : l < c := by
      by_contra hn
      have heq : l = c := le_antisymm hl.2 (le_of_not_gt hn)
      rw [heq] at hfl
      linarith
    have hcr : c < r := by
      by_contra hn
      have heq : r = c := le_antisymm (le_of_not_gt hn) hr.1
      rw [heq] at hfr
      linarith
    refine ⟨l, r, hlpos, hlc, hcr, hfl, hfr, ?_⟩
    intro x hx
    constructor
    · intro hxy
      by_cases hxc : x ≤ c
      · exact Or.inl (hleft.injOn ⟨hx, hxc⟩ ⟨hlpos, hlc.le⟩ (hxy.trans hfl.symm))
      · exact Or.inr (hright.injOn (le_of_not_ge hxc) hcr.le (hxy.trans hfr.symm))
    · rintro (rfl | rfl)
      · exact hfl
      · exact hfr
  · intro y hy x hx heq
    rcases hy with hy | hy
    · have hm := hmin x hx
      rw [heq] at hm
      linarith
    · have hb := hbelow x hx
      rw [heq] at hb
      linarith

end RatioCrossings
