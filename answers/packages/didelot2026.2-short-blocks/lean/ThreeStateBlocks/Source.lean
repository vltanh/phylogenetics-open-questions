module

public import ThreeStateBlocks.SourceDefs
public import ThreeStateBlocks.Known

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Real
open scoped Matrix

namespace ThreeStateBlocks

lemma undoTime (t : ℝ) : timeOf (changeProb t) = t := by
  unfold timeOf changeProb
  rw [show 1-4*(3/4*(1-exp (-4*t/3)))/3 = exp (-4*t/3) by ring, log_exp]
  ring

lemma undoLeave (t : ℝ) : elapsed (leave t) = t := by
  simp [elapsed, leave]

lemma positiveLeave (t : ℝ) (ht : 0 < t) : 0 < leave t ∧ leave t < 1 :=
  ⟨sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht)), sub_lt_self _ (exp_pos _)⟩

lemma positiveSource (s : Source) (hs : s.valid) : 0 < s.z ∧ 0 < s.u := by
  have h := mul_pos hs.2.1 hs.1
  exact ⟨h,div_pos h (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos h hs.2.2.1)))⟩

/-- `lem:source` Class mismatch probability increases strictly and has an explicit inverse. -/
theorem increasing :
    StrictMono changeProb ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ changeProb t ∧ changeProb t < 3/4) ∧
    (∀ t, timeOf (changeProb t) = t) := by
  have hi : StrictMono changeProb := by
    intro x y h
    have he := exp_lt_exp.mpr (by linarith : -4*y/3 < -4*x/3)
    unfold changeProb
    linarith
  refine ⟨hi,?_,undoTime⟩
  intro t ht
  have e := hi.monotone ht
  have g : changeProb 0 = 0 := by norm_num [changeProb]
  refine ⟨g ▸ e,?_⟩
  unfold changeProb
  linarith [exp_pos (-4*t/3)]

/-- `lem:source` The source parameters produce interior transitions and ordered satellite probabilities. -/
theorem sourceValidity (s : Source) (hs : s.valid) :
    s.params.active ∧ (∀ i, 0 ≤ s.params.p i ∧ s.params.p i < 3/4) ∧ 0 < s.params.p 0 := by
  obtain ⟨hx,hy⟩ := positiveSource s hs
  obtain ⟨ha,ha'⟩ := positiveLeave _ hx
  obtain ⟨hb,hb'⟩ := positiveLeave _ hy
  have h0 : changeProb 0 = 0 := by norm_num [changeProb]
  refine ⟨⟨⟨ha,ha',hb,hb',hs.2.2.2.2.2⟩,increasing.1 hs.2.2.2.2.1⟩,?_,?_⟩
  · intro i
    fin_cases i
    · exact increasing.2.1 _ hs.1.le
    · exact increasing.2.1 _ hs.2.2.2.1
    · exact increasing.2.1 _ (hs.2.2.2.1.trans hs.2.2.2.2.1.le)
  · exact h0 ▸ increasing.1 hs.1

/-- `thm:realize` Positive branch length and rate give a unique source parameter vector. -/
theorem decodeSource (s : Source) (hs : s.valid) :
    decode s.params = s := by
  have hz := (positiveSource s hs).1
  have hn := hs.1.ne'
  have hu := (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hz hs.2.2.1))).ne'
  have h : 1 + s.z / s.u = exp (s.z*s.extent) := by
    unfold Source.u
    field_simp
    ring
  have r : s.z / s.len = s.rate := mul_div_cancel_right₀ _ hn
  have d : log (1 + s.z / s.u) / s.z = s.extent := by
    rw [h, log_exp, mul_div_cancel_left₀ _ hz.ne']
  simp [decode, Source.params, undoTime, undoLeave, d, r]

lemma sourceFromProb (p : ℝ) (h : p < 3/4) : changeProb (timeOf p) = p := by
  unfold changeProb timeOf
  rw [show -4 * (-3/4*log (1-4*p/3))/3 = log (1-4*p/3) by ring, exp_log (by linarith)]
  ring

lemma reconstructLeave (x : ℝ) (hx : 0 < x ∧ x < 1) :
    0 < elapsed x ∧ leave (elapsed x) = x := by
  have h := sub_pos.mpr hx.2
  exact ⟨neg_pos.mpr (log_neg h (sub_lt_self _ hx.1)), by simp [leave, elapsed, exp_log h]⟩

/-- `thm:realize` Every active fork below the saturation limit with positive centre mean is a source model. -/
theorem realize (z : Params ℝ) (hz : z.active)
    (he : ∀ i, 0 ≤ z.p i ∧ z.p i < 3/4) (hp : 0 < z.p 0) :
    (decode z).valid ∧ (decode z).params = z := by
  obtain ⟨ha,ha'⟩ := reconstructLeave z.a ⟨hz.1.1,hz.1.2.1⟩
  obtain ⟨hb,hb'⟩ := reconstructLeave z.b ⟨hz.1.2.2.1,hz.1.2.2.2.1⟩
  have ht (i) := sourceFromProb (z.p i) (he i).2
  have h0 : changeProb 0 = 0 := by norm_num [changeProb]
  have hl : 0 < timeOf (z.p 0) := increasing.1.lt_iff_lt.mp (by rw [ht, h0]; exact hp)
  have hlo : 0 ≤ timeOf (z.p 1) := increasing.1.le_iff_le.mp (by rw [ht, h0]; exact (he _).1)
  have hi : timeOf (z.p 1) < timeOf (z.p 2) :=
    increasing.1.lt_iff_lt.mp (by rw [ht,ht]; exact hz.2)
  have hu := div_pos ha hb
  have hd := log_pos (lt_add_of_pos_right (1:ℝ) hu)
  have hx : (decode z).z = elapsed z.a := div_mul_cancel₀ _ hl.ne'
  have hy : (decode z).u = elapsed z.b := by
    unfold Source.u
    rw [hx]
    simp only [decode, mul_div_cancel₀ _ ha.ne', exp_log (show 0 < 1+elapsed z.a/elapsed z.b by linarith)]
    rw [add_sub_cancel_left]
    field_simp
  refine ⟨⟨hl,div_pos ha hl,div_pos hd ha,hlo,hi,hz.1.2.2.2.2⟩,?_⟩
  have hm : ![z.p 0,z.p 1,z.p 2] = z.p := by funext i; fin_cases i <;> rfl
  unfold Source.params
  rw [hx,hy,ha',hb']
  simp only [decode, ht, hm]

/-- `cor:branch` Identification from a nonsingular source excludes every competing source, including singular ones. -/
theorem branchFive (s t : Source) (hs : s.valid) (ht : t.valid)
    (ha : s.params.alpha ≠ 0)
    (same : ∀ ys : List Bool, ys.length = 5 → s.params.law ys = t.params.law ys) :
    s = t := by
  have h := (sourceValidity s hs).1
  have k := (sourceValidity t ht).1
  have he (i) : 0 ≤ t.params.p i ∧ t.params.p i ≤ 1 := by
    obtain ⟨hp,hp'⟩ := (sourceValidity t ht).2.1 i
    exact ⟨hp,by linarith⟩
  exact (decodeSource s hs).symm.trans ((congrArg decode
    (fiveOrdered _ _ ⟨h.1,ha,h.2⟩ k.1 k.2.le he same)).trans (decodeSource t ht))

/-- `cor:branch` At a fixed branch length distinct from the import times, four symbols determine the source. -/
theorem branchFour (s t : Source) (hs : s.valid) (ht : t.valid)
    (hl : s.len = t.len) (hp : s.len ≠ s.low) (hq : s.len ≠ s.high)
    (same : ∀ ys : List Bool, ys.length = 4 → s.params.law ys = t.params.law ys) :
    s = t := by
  have k := (sourceValidity t ht).1
  have h := knownCenter _ _ (sourceValidity s hs).1 k.1 k.2.le
    (increasing.1.injective.ne hp) (increasing.1.injective.ne hq) (congrArg changeProb hl) same
  exact (decodeSource s hs).symm.trans ((congrArg decode h).trans (decodeSource t ht))

end ThreeStateBlocks
