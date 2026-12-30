module

public import ThreeStateBlocks.Reduced

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace ThreeStateBlocks

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma meanRange (z : Params K) (hz : z.active) (l r : K)
    (he : ∀ i, l ≤ z.p i ∧ z.p i ≤ r) : l < z.mu ∧ z.mu < r := by
  have h1 := hz.2
  have hw := hz.1.2.2.2.2.1
  have hw' := sub_pos.mpr hz.1.2.2.2.2.2
  have hm : l < z.m := by
    unfold Params.m
    linarith [(he 1).1, mul_pos hw' (sub_pos.mpr h1)]
  have hm' : z.m < r := by
    unfold Params.m
    linarith [(he 2).2, mul_pos hw (sub_pos.mpr h1)]
  have hr := positive_r z hz.1
  have hs := positive_s z hz.1
  have f : z.r + z.s = 1 := by unfold Params.s; ring
  unfold Params.mu
  constructor
  · linarith [mul_le_mul_of_nonneg_left (he 0).1 hr.le, mul_lt_mul_of_pos_left hm hs,
      congrArg (fun x => x*l) f]
  · linarith [mul_le_mul_of_nonneg_left (he 0).2 hr.le, mul_lt_mul_of_pos_left hm' hs,
      congrArg (fun x => x*r) f]

/-- `thm:mimic` A conditional mean square bounds both effective emission roots. -/
theorem tripleRange (z : Params K) (hz : z.active)
    (u v : K) (hu : 0 < u) (hv : 0 < v)
    (h2 : 0 < z.C 2) (hw : u*v*z.C 2 = (z.C 1)^2) (ht : (v-u)*z.C 2 = z.T 1 1)
    (l r : K) (he : ∀ i, l ≤ z.p i ∧ z.p i ≤ r) :
    l ≤ z.mu - u ∧ z.mu + v ≤ r := by
  let f := z.frame 0 (z.alpha*z.d) z.beta
  have id (a : K) :
      (∑ i, z.pi i * ((z.p i-a)*((z.mu-a)*f i-z.C 1)^2)) =
        (z.mu-a)*z.C 2*(z.mu-u-a)*(z.mu+v-a) := by
    have e (i : Fin 3) : z.p i-a = z.mu-a+z.centered i := by unfold Params.centered; ring
    simp only [e]
    unfold f
    rw [quadraticMean z hz.1]
    linear_combination (z.mu-a)*hw - (z.mu-a)^2*ht
  have hp : ∀ i, 0 < z.pi i := (stationaryFork z.a z.b z.w
    ⟨hz.1.1,hz.1.2.1⟩ ⟨hz.1.2.2.1,hz.1.2.2.2.1⟩ hz.1.2.2.2.2).2.1.1
  obtain ⟨hl,hr⟩ := meanRange z hz l r he
  constructor
  · have h : 0 ≤ (z.mu-l)*z.C 2*(z.mu-u-l)*(z.mu+v-l) := by
      rw [← id]
      apply sum_nonneg
      intro i _
      exact mul_nonneg (hp i).le (mul_nonneg (sub_nonneg.mpr (he i).1) (sq_nonneg _))
    by_contra! hn
    exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hl) h2)
      (sub_neg.mpr hn)) (by linarith : 0 < z.mu+v-l)).not_ge h
  · have h : (z.mu-r)*z.C 2*(z.mu-u-r)*(z.mu+v-r) ≤ 0 := by
      rw [← id]
      apply sum_nonpos
      intro i _
      exact mul_nonpos_of_nonneg_of_nonpos (hp i).le
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he i).2) (sq_nonneg _))
    by_contra! hn
    exact (mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr hr) h2)
      (by linarith : z.mu-u-r < 0)) (sub_pos.mpr hn)).not_ge h

lemma decreasingCov (z : Params K) (hz : z.active) (ha : 0 ≤ z.alpha) :
    0 < z.C 2 ∧ z.C 2 < z.C 1 := by
  have hA : 0 ≤ z.A := mul_nonneg (mul_nonneg (positive_r _ hz.1).le
    (positive_s _ hz.1).le) (sq_nonneg _)
  have hB := activePositive _ hz
  have hb := positive_beta _ hz.1
  have hb' : z.beta < 1 := sub_lt_self _ hz.1.2.2.1
  have h := (sorted_modes _ hz.1).trans hb'
  unfold Params.C
  simp only [pow_one]
  refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg hA (sq_nonneg _)) (mul_pos hB (pow_pos hb 2)),?_⟩
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by nlinarith : z.alpha^2 ≤ z.alpha) hA)
    (mul_lt_mul_of_pos_left (by nlinarith : z.beta^2 < z.beta) hB)

/-- `thm:mimic` Every active fork with positive decreasing initial covariances admits a valid binary three-symbol match. -/
theorem tripleMimic (z : Params ℝ) (hz : z.active)
    (h2 : 0 < z.C 2) (h1 : z.C 2 < z.C 1) (l r : ℝ) (he : ∀ i, l ≤ z.p i ∧ z.p i ≤ r) :
    ∃ a b x y : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ l ≤ x ∧ x < y ∧ y ≤ r ∧
      ∀ ys : List Bool, ys.length = 3 →
        z.law ys = prob (startTwo a b) (binary a b) ![x,y] ys := by
  have h := h2.trans h1
  let b := 1-z.C 2/z.C 1
  let V := (z.C 1)^2/z.C 2
  let T := z.T 1 1/z.C 2
  let D := Real.sqrt (T^2+4*V)
  have hp : 0 < V := div_pos (pow_pos h 2) h2
  have H : D^2 = T^2+4*V := Real.sq_sqrt (by positivity)
  have hd : 0 ≤ D := Real.sqrt_nonneg _
  let u := (D-T)/2
  let v := (D+T)/2
  have hu : 0 < u := by unfold u; nlinarith
  have hv : 0 < v := by unfold v; nlinarith
  have hw : u*v = V := by unfold u v; linear_combination H / 4
  have ht : v-u = T := by unfold u v; ring
  have hb : 0 < b ∧ b < 1 := ⟨sub_pos.mpr ((div_lt_one h).mpr h1),sub_lt_self _ (div_pos h2 h)⟩
  have hm := tripleRange z hz u v hu hv h2
    (by rw [hw, div_mul_cancel₀ _ h2.ne']) (by rw [ht, div_mul_cancel₀ _ h2.ne']) l r he
  have p := smallParam u v b hu hv hb
  have q := smallParam v u b hv hu hb
  rw [add_comm v u] at q
  refine ⟨_,_,_,_,p.1,p.2,q.1,q.2,hm.1,by linarith,hm.2,
    reproduceTriple z hz.1 b u v (add_pos hu hv).ne' hb.1.ne' ?_ ?_ ?_⟩
  · rw [hw]
    unfold b V
    field_simp
    ring
  · rw [hw]
    unfold b V
    field_simp
    ring
  · rw [hw, ht]
    unfold b V T
    field_simp
    ring

/-- `thm:mimic` Nonnegative first mode ensures a binary match through three observations. -/
theorem positiveMimic (z : Params ℝ) (hz : z.active)
    (ha : 0 ≤ z.alpha) (l r : ℝ) (he : ∀ i, l ≤ z.p i ∧ z.p i ≤ r) :
    ∃ a b x y : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ l ≤ x ∧ x < y ∧ y ≤ r ∧
      ∀ ys : List Bool, ys.length = 3 →
        z.law ys = prob (startTwo a b) (binary a b) ![x,y] ys :=
  tripleMimic z hz (decreasingCov z hz ha).1 (decreasingCov z hz ha).2 l r he

end ThreeStateBlocks
