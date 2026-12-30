module

public import ThreeStateBlocks.Modes

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ThreeStateBlocks

variable {K : Type*} [Field K]

lemma zeroForms (z : Params K) (hd : z.d = 0) :
    z.C 1 = z.B * z.beta ∧ z.C 2 = z.C 1 * z.beta ∧
    z.T 1 1 = z.B * z.beta^2 * z.psi ∧ z.c = 0 := by
  simp [Params.C, Params.T, Params.A, Params.c, hd]
  constructor <;> ring

lemma balancedFourth (z : Params K) (hn : z.a + z.b ≠ 0) (hd : z.d = 0) :
    (z.beta-z.alpha) * (z.quad - (z.C 1)^2 - z.B*z.beta*(z.psi*z.beta)^2) =
      (z.beta^2 * z.B^2 * z.b) * z.alpha := by
  have hm : (z.beta-z.alpha) * z.r = z.s * z.b := by
    unfold Params.alpha Params.beta Params.s Params.r
    field_simp
    ring
  unfold Params.quad Params.c
  rw [hd]
  unfold Params.B
  linear_combination z.s * z.alpha * z.v^2 * z.beta^2 * hm

lemma satelliteRoots (z : Params K) :
    (z.p 1 - z.m) * (z.p 2 - z.m) = -z.v := by
  unfold Params.m Params.v
  ring

lemma transitionValues (z y : Params K) (ha : z.alpha = y.alpha) (hb : z.beta = y.beta) :
    z.a = y.a ∧ z.b = y.b ∧ z.r = y.r ∧ z.s = y.s := by
  unfold Params.alpha Params.beta at *
  have e : z.a = y.a := by linear_combination hb - ha
  have f : z.b = y.b := by linear_combination -hb
  simp [Params.s, Params.r, e, f]

lemma meanShift (z : Params K) : z.m = z.mu + z.c := by
  unfold Params.mu Params.s Params.c Params.d
  ring

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- `lem:flat` When the first contrast vanishes the consecutive fourth moment identifies the other root. -/
theorem identifyBalanced (z y : Params K) (hz : z.active) (hy : y.active)
    (h : Same4 z y) (hd : z.d = 0) (hd' : y.d = 0) :
    z.alpha = y.alpha ∧ z.beta = y.beta ∧ z.B = y.B ∧ z.c = y.c := by
  obtain ⟨e1,e2,e3,e4⟩ := zeroForms z hd
  obtain ⟨f1,f2,f3,f4⟩ := zeroForms y hd'
  have nB := (activePositive _ hz).ne'
  have nb := (positive_beta _ hz.1).ne'
  have hb : z.beta = y.beta := by
    have ne : z.C 1 ≠ 0 := e1.symm ▸ mul_ne_zero nB nb
    apply mul_left_cancel₀ ne
    rw [← e2, h.one, h.two, f2]
  have hB : z.B = y.B := by
    apply mul_right_cancel₀ nb
    rw [← e1, h.one, hb, f1]
  have hp : z.psi = y.psi := by
    apply mul_left_cancel₀ (mul_ne_zero nB (pow_ne_zero 2 nb))
    rw [← e3, h.consecutive, hb, hB, f3]
  refine ⟨?_,hb,hB,e4.trans f4.symm⟩
  have ef := balancedFourth z (add_pos hz.1.1 hz.1.2.2.1).ne' hd
  have ff := balancedFourth y (add_pos hy.1.1 hy.1.2.2.1).ne' hd'
  have eb : z.b = y.b := by
    unfold Params.beta at hb
    linear_combination -hb
  rw [← h.fourth, ← h.one, ← hb, ← hB, ← hp, ← eb] at ff
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 nb)
    (pow_ne_zero 2 nB)) hz.1.2.2.1.ne') nb)
  linear_combination (z.beta-z.alpha) * ff - (z.beta-y.alpha) * ef

/-- `lem:inverse` Recovery of the ordered satellite means and their mixing weight. -/
theorem identifyParams (z y : Params K) (hz : z.active) (hy : y.active)
    (h : Same4 z y) (ha : z.alpha = y.alpha) (hb : z.beta = y.beta)
    (hB : z.B = y.B) (hc : z.c = y.c) : z = y := by
  obtain ⟨ea,eb,er,es⟩ := transitionValues z y ha hb
  have ed : z.d = y.d := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr (positive_r z hz.1).ne')
    unfold Params.c at hc
    rw [← er] at hc
    exact hc
  have em : z.m = y.m := by rw [meanShift z, meanShift y, h.meanEq, hc]
  have e0 : z.p 0 = y.p 0 := by
    unfold Params.d at ed
    linear_combination ed + em
  have ev : z.v = y.v := by
    apply mul_left_cancel₀ (positive_s z hz.1).ne'
    have hf := hB
    unfold Params.B at hf
    rw [← es] at hf
    exact hf
  have ep : z.psi = y.psi := by
    have hA : z.A = y.A := by simp only [Params.A, er, es, ed]
    have hf : z.phi = y.phi := by simp only [Params.phi, er, es, ed]
    have ht := h.consecutive
    unfold Params.T at ht
    rw [← hA, ← hf, ← ha, ← hb, ← hc, ← hB] at ht
    apply mul_left_cancel₀ (mul_ne_zero (activePositive z hz).ne'
      (pow_ne_zero 2 (positive_beta z hz.1).ne'))
    linear_combination ht
  have esum : z.p 1 - z.m + (z.p 2 - z.m) = y.p 1 - y.m + (y.p 2 - y.m) := by
    unfold Params.psi Params.tau at ep
    linear_combination ep - hc
  have eprod := (satelliteRoots z).trans ((congrArg Neg.neg ev).trans (satelliteRoots y).symm)
  obtain ⟨ep1,ep2⟩ := sortedUnique _ _ _ _
    (sub_lt_sub_right hz.2 z.m) (sub_lt_sub_right hy.2 y.m) esum eprod
  have e1 : z.p 1 = y.p 1 := by linear_combination ep1 + em
  have e2 : z.p 2 = y.p 2 := by linear_combination ep2 + em
  have ew : z.w = y.w := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hz.2.ne)
    unfold Params.m at em
    rw [← e1, ← e2] at em
    linear_combination em
  have ep' : z.p = y.p := by
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  cases z
  cases y
  simp only [Params.mk.injEq] at *
  exact ⟨ea,eb,ew,ep'⟩

lemma carryZero (z y : Params K) (hz : z.separated) (hy : y.separated)
    (h : Same4 z y) (hd : z.d = 0) : y.d = 0 := by
  have he := (zeroContrast _ hz).mpr hd
  rw [h.one, h.two, h.three] at he
  exact (zeroContrast _ hy).mp he

/-- `thm:five` Four symbols identify every separated model with zero centre contrast within the full separated family. -/
theorem balancedFour (z y : Params K) (hz : z.separated) (hy : y.separated)
    (hd : z.d = 0) (same : ∀ ys : List Bool, ys.length = 4 → z.law ys = y.law ys) :
    z = y := by
  have h := (statsFour z y hz.1 hy.1).mpr same
  obtain ⟨ha,hb,hB,hc⟩ := identifyBalanced z y (sepActive hz) (sepActive hy) h hd
      (carryZero z y hz hy h hd)
  exact identifyParams z y (sepActive hz) (sepActive hy) h ha hb hB hc

/-- `thm:five` Five symbols determine all separated fork parameters without an anchor for the centre. -/
theorem fiveIdentify (z y : Params K) (hz : z.separated) (hy : y.separated)
    (same : ∀ ys : List Bool, ys.length = 5 → z.law ys = y.law ys) :
    z = y := by
  have h := statsFive z y hz.1 hy.1 same
  by_cases hd : z.d = 0
  · obtain ⟨ha,hb,hB,hc⟩ := identifyBalanced z y (sepActive hz) (sepActive hy) h.toSame4 hd
      (carryZero z y hz hy h.toSame4 hd)
    exact identifyParams z y (sepActive hz) (sepActive hy) h.toSame4 ha hb hB hc
  · obtain ⟨ha,hb,_,hB,hc⟩ := identifyModes z y hz hy h hd
    exact identifyParams z y (sepActive hz) (sepActive hy) h.toSame4 ha hb hB hc

end ThreeStateBlocks
