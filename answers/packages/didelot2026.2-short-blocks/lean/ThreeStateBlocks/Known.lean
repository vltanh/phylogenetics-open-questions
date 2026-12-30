module

public import ThreeStateBlocks.Invert
public import ThreeStateBlocks.Order

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ThreeStateBlocks

variable {K : Type*} [Field K]

lemma offsetValue (z : Params K) : offset z = z.s * z.d := by
  unfold offset Params.mu Params.d Params.s
  ring

lemma centerProduct (z : Params K) :
    (z.p 0-z.p 1)*(z.p 0-z.p 2) = z.d^2 - z.d*z.tau - z.v := by
  unfold Params.d Params.tau
  linear_combination satelliteRoots z

/-- `thm:five` A separated real fork excludes singular transitions and equal satellite means in an ordered competitor. -/
theorem fiveOrdered (z y : Params ℝ) (hz : z.separated) (hy : y.interior)
    (hs : y.p 1 ≤ y.p 2) (hb : ∀ i, 0 ≤ y.p i ∧ y.p i ≤ 1)
    (same : ∀ ys : List Bool, ys.length = 5 → z.law ys = y.law ys) :
    z = y := by
  have h : ¬hasBinary y := by
    rintro ⟨a,b,x,t,_,_,_,_,_,_,_,_,e⟩
    have he : block z.pi z.P z.p = block (startTwo a b) (binary a b) ![x,t] := by
      ext i j
      unfold block
      apply Eq.trans _ (e _)
      apply prefixLaw z.pi z.P z.p y.pi y.P y.p (forkRows _ _ _).1 (forkRows _ _ _).1 5 same
      simp [pairWord]
    have hr := rankFork z hz
    rw [he] at hr
    have hn := rankBound (startTwo a b) (binary a b) ![x,t]
    omega
  have hf := mt (orderExact y hy hs hb).mpr h
  exact fiveIdentify z y hz ⟨hy,fun e => hf (Or.inr e),hs.lt_of_ne (fun e => hf (Or.inl e))⟩ same

/-- `thm:known` A pivot at the known centre isolates the satellite persistence. -/
theorem centerIdentity (z : Params K) :
    pivot z = -(z.B*z.s*z.beta^2) * ((z.p 0-z.p 1)*(z.p 0-z.p 2)) ∧
    pivot z * z.beta =
      offset z * z.T 1 2 - (offset z)^2 * z.C 3 + z.C 1 * z.C 2 := by
  rw [centerProduct]
  unfold pivot
  rw [offsetValue]
  unfold Params.C Params.T Params.A Params.B Params.psi Params.c Params.phi Params.s
  constructor <;> ring

variable [LinearOrder K] [IsStrictOrderedRing K]

lemma modeRatio (z : Params K) (hz : z.interior) :
    z.beta*z.C 1 - z.C 2 = (z.b*(offset z)^2)*z.alpha := by
  have e : (z.beta-z.alpha)*z.r = z.s * z.b := by
    have hn := (add_pos hz.1 hz.2.2.1).ne'
    unfold Params.alpha Params.beta Params.s Params.r
    field_simp
    ring
  rw [offsetValue]
  unfold Params.C Params.A
  linear_combination z.s * z.d^2 * z.alpha * e

/-- `thm:known` A known centre distinct from both satellite means permits recovery at length four, including singular transitions. -/
theorem knownCenter (z y : Params K) (hz : z.active) (hi : y.interior)
    (hsort : y.p 1 ≤ y.p 2) (hp : z.p 0 ≠ z.p 1) (hq : z.p 0 ≠ z.p 2) (he : z.p 0 = y.p 0)
    (same : ∀ ys : List Bool, ys.length = 4 → z.law ys = y.law ys) :
    z = y := by
  have hs := (statsFour z y hz.1 hi).mpr same
  have ho : offset z = offset y := by rw [offset, offset, he, hs.meanEq]
  have op : pivot z = pivot y := by
    unfold pivot
    rw [ho, hs.one, hs.two, hs.consecutive]
  have np : pivot z ≠ 0 := by
    rw [(centerIdentity z).1]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (activePositive z hz).ne'
      (positive_s z hz.1).ne') (pow_ne_zero _ (positive_beta z hz.1).ne')))
      (mul_ne_zero (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hq))
  have hy : y.active := by
    refine ⟨hi,hsort.lt_of_ne ?_⟩
    intro e
    apply np
    rw [op,(centerIdentity y).1]
    simp [Params.B, Params.v, e]
  have hb : z.beta = y.beta := by
    apply mul_left_cancel₀ np
    rw [(centerIdentity z).2, op, (centerIdentity y).2, ho, hs.spaced, hs.one, hs.two, hs.three]
  by_cases h : offset z = 0
  · rw [offsetValue] at h
    rw [offsetValue, offsetValue, h] at ho
    have hd := (mul_eq_zero.mp h).resolve_left (positive_s z hz.1).ne'
    have hf := (mul_eq_zero.mp ho.symm).resolve_left (positive_s y hy.1).ne'
    obtain ⟨ha,_,hB,hc⟩ := identifyBalanced z y hz hy hs hd hf
    exact identifyParams z y hz hy hs ha hb hB hc
  have eb : z.b = y.b := by
    unfold Params.beta at hb
    linear_combination -hb
  have ha : z.alpha = y.alpha := by
    apply mul_left_cancel₀ (mul_ne_zero hz.1.2.2.1.ne' (pow_ne_zero 2 h))
    rw [← modeRatio z hz.1, eb, ho, ← modeRatio y hy.1, hb, hs.one, hs.two]
  obtain ⟨_,_,er,es⟩ := transitionValues z y ha hb
  have ed : z.d = y.d := by
    apply mul_left_cancel₀ (positive_s z hz.1).ne'
    rw [← offsetValue, ho, offsetValue, es]
  have ec : z.c = y.c := by simp only [Params.c, er, ed]
  have eB : z.B = y.B := by
    have eA : z.A = y.A := by simp only [Params.A, er, es, ed]
    apply mul_right_cancel₀ (positive_beta z hz.1).ne'
    have e := hs.one
    simp only [Params.C, pow_one, ← hb, ← ha, ← eA] at e
    linear_combination e
  exact identifyParams z y hz hy hs ha hb eB ec

/-- `cor:fixed` Three observations can agree at fixed centre, fixed entry and fixed high mean. -/
theorem knownSharp (word : List Bool) (len : word.length = 3) :
    prob (start (1/2 : K) (2/5) (1/2)) (fork (1/2) (2/5) (1/2)) ![1/8,3/8,5/8] word =
    prob (start (1/2 : K) (3/10) (7/9)) (fork (1/2) (3/10) (7/9)) ![1/8,23/56,5/8] word := by
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, word = [x,y,z] := by
    match word with
    | [x,y,z] => exact ⟨x,y,z,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  cases x <;> cases y <;> cases z <;>
    norm_num [prob, start, fork, advance, density, Fin.sum_univ_succ]

end ThreeStateBlocks
