module

public import FourCycleCalibration.Mixed
public import FourCycleCalibration.Parity

@[expose] public noncomputable section

open Finset

namespace FourCycleCalibration

set_option maxHeartbeats 1000000


lemma log_gap {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    y - x ≤ Real.log y - Real.log x := by
  have hp := hx.trans_le hxy
  have hsign := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hx.ne' hp.ne'] at hsign
  have hd : x/y ≤ 1 - (y-x) := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hxy)]
  linarith

lemma triangle_core {x y m u : ℝ} (hm : 0 < m) (hmx : m ≤ x) (hxy : x ≤ y)
    (hy : y ≤ u) (hu : u < 1) :
    x*y*(1-u)^2 ≤ x*y*(1-m)^2 - m*(x-y)^2 := by
  have hx := hm.trans_le hmx
  have hp := hx.trans_le hxy
  have hm' := sub_pos.mpr ((hmx.trans hxy).trans_lt (hy.trans_lt hu))
  have hx' := sub_pos.mpr (hxy.trans_lt (hy.trans_lt hu))
  have hy' := sub_pos.mpr (hy.trans_lt hu)
  have hu' := sub_pos.mpr hu
  calc
    _ ≤ x*y*(1-y)^2 := by gcongr
    _ ≤ x*y*(1-x)^2 - x*(x-y)^2 := by
      have h := mul_nonneg (mul_pos hx hy').le
        (sub_nonneg.mpr (pow_le_pow_left₀ hx.le hxy 2))
      linarith only [h]
    _ ≤ _ := by gcongr

lemma triangle_ratio {x y m u b c g : ℝ} (hm : 0 < m) (hmx : m ≤ x) (hxy : x ≤ y)
    (hy : y ≤ u) (hu : u < 1) (hb : 0 < b) (hb' : b ≤ 1) (hc : 0 < c) (hc' : c ≤ 1)
    (hg : 0 < g) (hg' : g < 1) :
    g*(1-g)*min b c*(1-u)^2 ≤
    Real.log (x*y*(g*m*b+(1-g)*c)*(g*b+(1-g)*m*c)) -
    Real.log ((g*x*b+(1-g)*y*c)*(g*y*b+(1-g)*x*c)*m) := by
  have hx := hm.trans_le hmx
  have hyp := hx.trans_le hxy
  have hy' := hy.trans hu.le
  have hx' := hxy.trans hy'
  have hm' := hmx.trans hx'
  have hh := sub_pos.mpr hg'
  have hmu := sub_pos.mpr hu
  have hcore := triangle_core hm hmx hxy hy hu
  have hid : x*y*(g*m*b+(1-g)*c)*(g*b+(1-g)*m*c) -
      (g*x*b+(1-g)*y*c)*(g*y*b+(1-g)*x*c)*m =
      g*(1-g)*b*c*(x*y*(1-m)^2-m*(x-y)^2) := by ring
  have hx₁ : g*m*b+(1-g)*c ≤ max b c := by
    calc
      _ ≤ g*1*max b c+(1-g)*max b c := by gcongr <;> simp
      _ = max b c := by ring
  have hx₂ : g*b+(1-g)*m*c ≤ 1 := by
    calc
      _ ≤ g*1+(1-g)*1*1 := by gcongr
      _ = 1 := by ring
  let P := (g*x*b+(1-g)*y*c)*(g*y*b+(1-g)*x*c)*m
  let R := x*y*(g*m*b+(1-g)*c)*(g*b+(1-g)*m*c)
  have hP : 0 < P := by unfold P; positivity
  have hR : 0 < R := by unfold R; positivity
  have hbound : R ≤ x*y*max b c := by
    unfold R
    calc
      _ ≤ x*y*max b c*1 := by gcongr
      _ = _ := by ring
  have hmin : min b c * max b c = b*c := by
    rcases le_total b c with h | h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,mul_comm]
  have hratio : g*(1-g)*min b c*(1-u)^2 ≤ (R-P)/R := by
    rw [le_div_iff₀ hR]
    calc
      _ ≤ g*(1-g)*min b c*(1-u)^2*(x*y*max b c) := by gcongr
      _ = g*(1-g)*b*c*(x*y*(1-u)^2) := by
        linear_combination g*(1-g)*(1-u)^2*x*y*hmin
      _ ≤ g*(1-g)*b*c*(x*y*(1-m)^2-m*(x-y)^2) := by gcongr
      _ = _ := hid.symm
  apply hratio.trans
  rw [sub_div, div_self hR.ne']
  have hlog := Real.log_le_sub_one_of_pos (div_pos hP hR)
  rw [Real.log_div hP.ne' hR.ne'] at hlog
  change 1 - P/R ≤ Real.log R - Real.log P
  linarith


/-- `thm:mixed` -/
theorem triangle_signal (a b c : DNABase) (hab : a+b=c)
    (A B C : DNABase → ℝ) (hA : A 0 = 1) (hB : B 0 = 1) (hC : C 0 = 1)
    (g u : ℝ) (hm : 0 < A c) (hmx : A c ≤ A a) (hxy : A a ≤ A b)
    (hy : A b ≤ u) (hu : u < 1) (hb : 0 < B c) (hb' : B c ≤ 1)
    (hc : 0 < C c) (hc' : C c ≤ 1) (hg : 0 < g) (hg' : g < 1) :
    g*(1-g)*min (B c) (C c)*(1-u)^2 ≤
    -delta a b c (fun i j => Real.log (triangleFactor g A B C i j)) := by
  have hx := hm.trans_le hmx
  have hyp := hx.trans_le hxy
  have hh := sub_pos.mpr hg'
  have h := triangle_ratio hm hmx hxy hy hu hb hb' hc hc' hg hg'
  have hd (i : DNABase) : triangleFactor g A B C i i = A i := by
    simp only [triangleFactor, freq_double, hB, hC]
    ring
  simp only [delta, hd, hA, Real.log_one]
  simp only [triangleFactor, add_comm b a, hab, zero_add, add_zero, hA, mul_one]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul hx.ne' hyp.ne', Real.log_mul (by positivity) hm.ne',
    Real.log_mul (by positivity) (by positivity)] at h
  linarith


/-- `lem:scores` -/
theorem crossing_signal (H u : ℝ) (hH : 0 < H) (hHu : H ≤ u) (hu : u < 1) :
    1-u^2 ≤ Real.log 1 - Real.log (H^2) := by
  have hm := hHu.trans hu.le
  exact le_trans (by gcongr) (log_gap (by positivity : 0 < H^2) (by nlinarith) le_rfl)

/-- `lem:scores` -/
theorem cycle_signal (a b c d g : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 < c) (hc' : c ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1) (hg : 0 < g) (hg' : g < 1) :
    ∀ gap : ℝ, gap ≤ min (g*a*c*(1-b^2)) ((1-g)*b*d*(1-a^2)) →
    gap ≤ cycleResidual a b c d g (X a b c d g) ∧ gap ≤ cycleResidual a b c d g (Y a b c d g) ∧
    cycleResidual a b c d g (X a b c d g) + gap ≤ cycleResidual a b c d g (Z a b c d g) ∧
    cycleResidual a b c d g (Y a b c d g) + gap ≤ cycleResidual a b c d g (Z a b c d g) := by
  intro gap hgap
  unfold cycleResidual
  obtain ⟨hz,hzx,hzy⟩ := positive_cycle_products ha ha' hb hb' hc hd hg hg'
  obtain ⟨h₁,h₂,h₃⟩ := fourth_gap_identities a b c d g
  obtain ⟨h₄,h₅⟩ := product_gap_identities a b c d g
  have hx : X a b c d g ≤ fourthCore a b c d g := by linarith
  have hy : Y a b c d g ≤ fourthCore a b c d g := by linarith
  have hm : fourthCore a b c d g ≤ 1 := by
    have hh := sub_pos.mpr hg'
    unfold fourthCore
    calc
      _ ≤ g*1*1+(1-g)*1*1 := by gcongr
      _ = 1 := by ring
  have h₆ := log_gap (hz.trans hzx) hx hm
  have h₇ := log_gap (hz.trans hzy) hy hm
  have h₈ := log_gap hz hzx.le (hx.trans hm)
  have h₉ := log_gap hz hzy.le (hy.trans hm)
  have hl := min_le_left (g*a*c*(1-b^2)) ((1-g)*b*d*(1-a^2))
  have hr := min_le_right (g*a*c*(1-b^2)) ((1-g)*b*d*(1-a^2))
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩


/-- `thm:mixed` -/
theorem shape_margin {J : Type} (R : Scan J) (Q : Entry → ℝ) (gap : ℝ) (hg : 0 < gap)
    (p : Profile) (h : Shape R Q gap p) :
    Margin gap p (singleScore R Q) (mixedScore R Q) := by
  cases p with
  | cycle o =>
    obtain ⟨a,b,c,d,g,ha,ha',hb,hb',hc,hc',hd,hd',hg₁,hg₂,hs,hz,hxy⟩ := h
    obtain ⟨hx,hy,hxz,hyz⟩ := cycle_signal a b c d g ha ha' hb hb' hc hc' hd hd' hg₁ hg₂ gap hs
    constructor
    · intro s
      by_cases he : s = o
      · rw [he,hz]; linarith
      rcases hxy s he with h₁|h₁
      · exact h₁.symm ▸ hx
      · exact h₁.symm ▸ hy
    · intro s he
      rw [hz]
      rcases hxy s he with h₁|h₁
      · rw [h₁]; exact hxz
      · rw [h₁]; exact hyz
  | bridge b =>
    obtain ⟨hz,ht,hf⟩ := h
    refine ⟨hz,?_,?_⟩
    · intro j
      obtain ⟨hab,U,V,hF⟩ := ht j
      exact mixed_bridge_zero _ _ _ hab _ _ U V hF
    · intro s hne
      rcases hf s hne with ⟨H,u,hH,hu,hu',hs,h₀⟩|⟨j,hj⟩
      · left
        rw [h₀]
        exact hs.trans (crossing_signal H u hH hu hu')
      right
      refine ⟨j,?_⟩
      obtain ⟨L,H,f,h,k,A,B,C,g,u,hab,hA,hB,hC,hm,hmx,hxy,hy,hu,hb,hb',hc,hc',hp,hp',hs,hF,hL⟩ := hj
      have he := mixed_endpoint _ _ _ hab (R.flip j) _ L H
        (fun i z => Real.log (triangleFactor g A B C i z)) f h k hF hL
      have htr := triangle_signal _ _ _ hab A B C hA hB hC g u hm hmx hxy hy hu hb hb' hc hc' hp hp'
      exact le_trans (by unfold mixedScore; unfold shifted at he; linarith only [he,htr,hs])
        (neg_le_abs _)


/-- `thm:mixed` -/
theorem triangle_budget (l g₀ g b c : ℝ) (j k L : ℕ)
    (hl : 0 < l) (hl' : l ≤ 1) (hp : 0 < g₀)
    (hg : g₀ ≤ g) (hg' : g₀ ≤ 1-g) (hj : j+2 ≤ L) (hk : k+2 ≤ L)
    (hb : l^j ≤ b) (hc : l^k ≤ c) :
    g₀*(1-g₀)*l^(L-2) ≤ g*(1-g)*min b c := by
  have hgp := hp.trans_le hg
  have hgp' := hp.trans_le hg'
  have h₁ : g₀*(1-g₀) ≤ g*(1-g) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hg')]
  have h₂ : l^(L-2) ≤ min b c := le_min
    ((pow_le_pow_of_le_one hl.le hl' (show j ≤ L-2 by omega)).trans hb)
    ((pow_le_pow_of_le_one hl.le hl' (show k ≤ L-2 by omega)).trans hc)
  exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

/-- `lem:scores` -/
theorem cycle_budget (l u g₀ g x y z : ℝ) (i j L : ℕ)
    (hl : 0 < l) (hl' : l ≤ 1) (hu : u < 1) (hp : 0 < g₀)
    (hg : g₀ ≤ g) (hL : i+j+2 ≤ L)
    (hx : l^i ≤ x) (hy : l^j ≤ y) (hz : 0 < z) (hz' : z ≤ u) :
    g₀*(1-g₀)*l^(L-2)*(1-u)^2 ≤ g*x*y*(1-z^2) := by
  have hxy := pow_le_pow_of_le_one hl.le hl' (show i+j ≤ L-2 by omega)
  rw [pow_add] at hxy
  have hx' := (pow_pos hl i).trans_le hx
  have hy' := (pow_pos hl j).trans_le hy
  have hgp := hp.trans_le hg
  have hu' := sub_pos.mpr hu
  have h₁ : (1-u)^2 ≤ 1-z^2 := calc
    _ ≤ (1-u)^1 := pow_le_pow_of_le_one hu'.le (by linarith) (by decide)
    _ ≤ _ := by nlinarith
  have h₂ : g₀*(1-g₀) ≤ g := by nlinarith
  calc
    _ ≤ g*(l^i*l^j)*(1-z^2) := by gcongr
    _ = g*l^i*l^j*(1-z^2) := by ring
    _ ≤ _ := by
      have hz'' : 0 < 1-z^2 := by nlinarith
      gcongr

end FourCycleCalibration
