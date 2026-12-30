module

public import ThreeStateBlocks.OriginDefs
public import ThreeStateBlocks.Invert

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open scoped Matrix

namespace ThreeStateBlocks

variable {K : Type*} [Field K]

/-- `thm:tag` Summing out a persistent origin tag leaves exactly the fork with the mixed entry probability. -/
theorem mergeTags (a b q u v : K) (p : Vec K 3) (x : Vec K 5) (ys : List Bool) :
    prob x (splitP a b q u v) (duplicate p) ys =
      prob (pool x) (fork a b (mixture q u v)) p ys := by
  have step (d : Vec K 5) (y : Bool) :
      pool (advance (splitP a b q u v) (duplicate p) d y) =
        advance (fork a b (mixture q u v)) p (pool d) y := by
    funext i
    cases y <;> fin_cases i <;>
      simp [pool, advance, density, duplicate, splitP, fork, mixture, Fin.sum_univ_succ] <;> ring
  have words (d : Vec K 5) :
      pool (ys.foldl (advance (splitP a b q u v) (duplicate p)) d) =
        ys.foldl (advance (fork a b (mixture q u v)) p) (pool d) := by
    induction ys generalizing d with
    | nil => rfl
    | cons y ys ih => simp only [List.foldl_cons,ih,step]
  unfold prob
  rw [← words]
  simp only [Fin.sum_univ_succ, pool]
  simp
  ring

/-- `thm:tag` For matching calibration, the stationary tagged and untagged laws agree at all lengths. -/
theorem tagLikelihood (z : Params K) (q u v : K) (hw : mixture q u v = z.w)
    (ys : List Bool) :
    taggedLaw z q u v ys = z.law ys := by
  have he : pool (splitStart z.a z.b q u v) = start z.a z.b (mixture q u v) := by
    funext i
    fin_cases i <;> simp [pool, splitStart, start, mixture] <;> ring
  unfold taggedLaw
  rw [mergeTags, he, hw]
  rfl

/-- `thm:bounds` External calibration of distinct class propensities recovers the origin fraction. -/
theorem calibratedRate (q u v w : K) (hu : u ≠ v) :
    mixture q u v = w ↔ q = (w-v)/(u-v) := by
  rw [eq_div_iff (sub_ne_zero.mpr hu)]
  unfold mixture
  constructor <;> intro h <;> linear_combination h

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- `thm:tag` The tagged extension has stochastic rows and a reversible stationary probability. -/
theorem tagStationary (a b q u v : K)
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    stochastic (splitP a b q u v) ∧
    (∀ i, 0 ≤ splitStart a b q u v i) ∧ (∑ i, splitStart a b q u v i) = 1 ∧
    steady (splitStart a b q u v) (splitP a b q u v) ∧
    balanced (splitStart a b q u v) (splitP a b q u v) := by
  obtain ⟨ha,ha'⟩ := ha
  obtain ⟨hb,hb'⟩ := hb
  obtain ⟨hq,hq'⟩ := hq
  obtain ⟨hu,hu'⟩ := hu
  obtain ⟨hv,hv'⟩ := hv
  have hs := add_pos ha hb
  have eq := sub_nonneg.mpr hq'
  have eu := sub_nonneg.mpr hu'
  have ev := sub_nonneg.mpr hv'
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [splitP] <;> first | positivity | linarith
  · intro i
    fin_cases i <;> simp [splitP, Fin.sum_univ_succ]
    ring
  · intro i
    fin_cases i <;> simp [splitStart] <;> positivity
  · simp [splitStart, Fin.sum_univ_succ]
    field_simp
    ring
  · intro i
    fin_cases i <;> simp [splitStart, splitP, Fin.sum_univ_succ] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [splitP, splitStart] <;> ring

/-- `thm:calibrated` A known ordered calibration and the tagged five-symbol law identify the fork and origin fraction. -/
theorem calibratedFive (z y : Params K) (hz : z.separated) (hy : y.separated)
    (q r u v : K) (hu : v < u) (hw : mixture q u v = z.w) (hj : mixture r u v = y.w)
    (he : ∀ ys : List Bool, ys.length = 5 → taggedLaw z q u v ys = taggedLaw y r u v ys) :
    z = y ∧ q = r := by
  have h : z = y := by
    apply fiveIdentify _ _ hz hy
    intro ys len
    rw [← tagLikelihood z q u v hw, ← tagLikelihood y r u v hj, he _ len]
  exact ⟨h, ((calibratedRate _ _ _ _ hu.ne').mp hw).trans (by
    rw [h]; exact ((calibratedRate _ _ _ _ hu.ne').mp hj).symm)⟩

/-- `thm:bounds` Unknown strictly ordered calibration admits every origin fraction at every word length. -/
theorem anyFraction (z : Params K) (hz : z.interior)
    (q : K) (hq : 0 ≤ q ∧ q ≤ 1) :
    ∃ u v : K, 0 < v ∧ v < u ∧ u < 1 ∧ mixture q u v = z.w ∧
      ∀ ys, taggedLaw z q u v ys = z.law ys := by
  let x := z.w*(1-z.w)
  obtain ⟨hw,hw'⟩ := hz.2.2.2.2
  have hx : 0 < x := mul_pos hw (sub_pos.mpr hw')
  have hm : mixture q (z.w + (1-q)*x) (z.w-q*x) = z.w := by unfold mixture; ring
  refine ⟨_,_,?_,?_,?_,hm,tagLikelihood _ _ _ _ hm⟩
  · have h := mul_le_mul_of_nonneg_right hq.2 hx.le
    unfold x at *
    nlinarith
  · linarith
  · have h := mul_le_mul_of_nonneg_right hq.1 hx.le
    unfold x at *
    nlinarith

end ThreeStateBlocks
