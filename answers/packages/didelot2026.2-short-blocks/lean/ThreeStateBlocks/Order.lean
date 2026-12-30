module

public import ThreeStateBlocks.Singular

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open scoped Matrix

namespace ThreeStateBlocks

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma encloseRoots (z : Params K) (hz : z.interior)
    (u v : K) (hu : 0 < u) (hv : 0 < v) (hb : u*v = z.B) (hp : v-u = z.psi)
    (l r : K) (he : ∀ i, l ≤ z.p i ∧ z.p i ≤ r) :
    l ≤ z.mu - u ∧ z.mu - u ≤ r ∧ l ≤ z.mu + v ∧ z.mu + v ≤ r := by
  let m' := (1-z.w)*z.p 1 + z.w*z.p 2
  have hs := (positive_s z hz).le
  have hr := (positive_r z hz).le
  have hw := hz.2.2.2.2.1.le
  have hw' := (sub_pos.mpr hz.2.2.2.2.2).le
  have lower (a b q : K) (ha : l ≤ a) (hb : l ≤ b) (hq : 0 ≤ q) (hq' : 0 ≤ 1-q) :
      l ≤ q*a+(1-q)*b := by
    linarith [mul_le_mul_of_nonneg_left ha hq, mul_le_mul_of_nonneg_left hb hq']
  have upper (a b q : K) (ha : a ≤ r) (hb : b ≤ r) (hq : 0 ≤ q) (hq' : 0 ≤ 1-q) :
      q*a+(1-q)*b ≤ r := by
    linarith [mul_le_mul_of_nonneg_left ha hq, mul_le_mul_of_nonneg_left hb hq']
  have hm := lower _ _ _ (he 1).1 (he 2).1 hw hw'
  have hm' := upper _ _ _ (he 1).2 (he 2).2 hw hw'
  have hl : l ≤ z.mu := lower _ _ _ (he 0).1 hm hr hs
  have hh : z.mu ≤ r := upper _ _ _ (he 0).2 hm' hr hs
  have hL : l ≤ m' := by
    unfold m'
    rw [add_comm]
    exact lower _ _ _ (he 2).1 (he 1).1 hw hw'
  have hR : m' ≤ r := by
    unfold m'
    rw [add_comm]
    exact upper _ _ _ (he 2).2 (he 1).2 hw hw'
  have hf (t : K) :
      (z.mu-u-t)*(z.mu+v-t) =
        z.r*(z.p 0-t)*(m'-t) + z.s*(z.p 1-t)*(z.p 2-t) := by
    calc
      _ = (z.mu-t)*(z.mu-t+(v-u))-u*v := by ring
      _ = _ := by
        rw [hp, hb]
        unfold Params.psi Params.c Params.mu Params.d Params.tau Params.B
          Params.v Params.s Params.m m'
        ring
  have fr : 0 ≤ (z.mu-u-l)*(z.mu+v-l) := by
    rw [hf]
    exact add_nonneg (mul_nonneg (mul_nonneg hr (sub_nonneg.mpr (he 0).1)) (sub_nonneg.mpr hL))
      (mul_nonneg (mul_nonneg hs (sub_nonneg.mpr (he 1).1)) (sub_nonneg.mpr (he 2).1))
  have fl : 0 ≤ (z.mu-u-r)*(z.mu+v-r) := by
    rw [hf]
    exact add_nonneg
      (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr (he 0).2)) (sub_nonpos.mpr hR))
      (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr (he 1).2)) (sub_nonpos.mpr (he 2).2))
  refine ⟨?_,by linarith,by linarith,?_⟩
  · by_contra! h
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr h) (by linarith : 0 < z.mu+v-l)).not_ge fr
  · by_contra! h
    exact (mul_neg_of_neg_of_pos (by linarith : z.mu-u-r < 0) (sub_pos.mpr h)).not_ge fl

lemma rootsExist (z : Params ℝ) (h : z.active) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u*v = z.B ∧ v-u = z.psi := by
  let x := Real.sqrt (z.psi^2 + 4*z.B)
  have hB := activePositive z h
  have he : x^2 = z.psi^2 + 4*z.B := Real.sq_sqrt (by positivity)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  refine ⟨(x-z.psi)/2,(x+z.psi)/2,?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · linear_combination he / 4
  · ring

lemma smallParam (x y b : K) (hx : 0 < x) (hy : 0 < y) (hb : 0 < b ∧ b < 1) :
    0 < b*x/(x+y) ∧ b*x/(x+y) < 1 := by
  have hn := add_pos hx hy
  exact ⟨div_pos (mul_pos hb.1 hx) hn, (div_lt_one hn).mpr
    (by linarith [mul_lt_mul_of_pos_right hb.2 hx])⟩

/-- `thm:order` The singular projection uses valid probabilities within the emission range. -/
theorem singularBinary (z : Params ℝ) (hz : z.active) (h : z.alpha = 0)
    (l r : ℝ) (he : ∀ i, l ≤ z.p i ∧ z.p i ≤ r) :
    ∃ a b x y : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ l ≤ x ∧ x < y ∧ y ≤ r ∧
      ∀ ys : List Bool, z.law ys = prob (startTwo a b) (binary a b) ![x,y] ys := by
  obtain ⟨u,v,hu,hv,hb,hp⟩ := rootsExist z hz
  have e := encloseRoots z hz.1 u v hu hv hb hp l r he
  have f : 0 < z.b ∧ z.b < 1 := ⟨hz.1.2.2.1,hz.1.2.2.2.1⟩
  have e1 := smallParam u v z.b hu hv f
  have e2 := smallParam v u z.b hv hu f
  rw [add_comm v u] at e2
  exact ⟨_,_,_,_,e1.1,e1.2,e2.1,e2.2,e.1,by linarith,e.2.2.2,
    singularProjection z hz.1 h u v (add_pos hu hv).ne' hb hp⟩

/-- `thm:order` The interior binary boundary consists exactly of equal satellite means or singular transitions. -/
theorem orderExact (z : Params ℝ) (hz : z.interior)
    (hp : z.p 1 ≤ z.p 2) (he : ∀ i, 0 ≤ z.p i ∧ z.p i ≤ 1) :
    hasBinary z ↔ z.p 1 = z.p 2 ∨ z.alpha = 0 := by
  constructor
  · rintro ⟨a,b,x,y,_,_,_,_,_,_,_,_,h⟩
    by_contra! hd
    have hr := rankFork z ⟨hz,hd.2,hp.lt_of_ne hd.1⟩
    have hb : block z.pi z.P z.p = block (startTwo a b) (binary a b) ![x,y] := by
      ext i j
      exact h _
    rw [hb] at hr
    have hn := rankBound (startTwo a b) (binary a b) ![x,y]
    omega
  · intro h
    by_cases hy : z.p 1 = z.p 2
    · refine ⟨z.a,z.b,z.p 0,z.p 1,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,
        (he 0).1,(he 0).2,(he 1).1,(he 1).2,?_⟩
      intro ys
      have f : z.p = ![z.p 0,z.p 1,z.p 1] := by
        funext i
        fin_cases i <;> simp [hy]
      unfold Params.law
      conv => lhs; rw [f]
      exact equalEmissions _ _ _ _ _ _
    obtain ⟨a,b,x,y,ha,ha',hb,hb',hx,hxy,hy',hl⟩ :=
      singularBinary z ⟨hz,hp.lt_of_ne hy⟩ (h.resolve_left hy) 0 1 he
    exact ⟨a,b,x,y,ha,ha',hb,hb',hx,hxy.le.trans hy',hx.trans hxy.le,hy',hl⟩

/-- `cor:alias` Two strictly ordered singular forks have the same law at every length. -/
theorem singularAlias (ys : List Bool) :
    prob (start (1/2 : K) (1/2) (2/5)) (fork (1/2) (1/2) (2/5))
      ![1/8,5/16,5/8] ys =
    prob (start (1/2) (1/2) (25/49)) (fork (1/2) (1/2) (25/49))
      ![31/160,9/32,47/80] ys := by
  let z : Params K := ⟨1/2,1/2,2/5,![1/8,5/16,5/8]⟩
  let y : Params K := ⟨1/2,1/2,25/49,![31/160,9/32,47/80]⟩
  have hz : z.interior := by norm_num [z, Params.interior]
  have hy : y.interior := by norm_num [y, Params.interior]
  have f : z.mu = y.mu := by norm_num [z, y, Params.mu, Params.s, Params.r, Params.m]
  change z.law ys = y.law ys
  rw [singularProjection z hz _ (1/16) (3/16), singularProjection y hy _ (1/16) (3/16), f]
  all_goals norm_num [z, y, Params.alpha, Params.B, Params.v, Params.s, Params.r, Params.psi,
    Params.c, Params.tau, Params.d, Params.m]

end ThreeStateBlocks
