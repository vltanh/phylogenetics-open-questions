import QuartetDesign.Model

set_option autoImplicit false

namespace QuartetDesign

theorem mix_le {t x y L : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (hx : x ≤ L) (hy : y ≤ L) :
    mix t x y ≤ L := by
  unfold mix
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx),
    mul_nonneg ht.1 (sub_nonneg.mpr hy)]

theorem interp5_le (a b c d e : ℝ) (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1) (he : 0 ≤ e ∧ e ≤ 1)
    (f : Bool → Bool → Bool → Bool → Bool → ℝ) (L : ℝ)
    (hf : ∀ i j k l r, f i j k l r ≤ L) : interp5 a b c d e f ≤ L := by
  unfold interp5 interp4 interp3 interp2 interp1
  apply mix_le ha <;> apply mix_le hb <;> apply mix_le hc <;>
    apply mix_le hd <;> apply mix_le he <;> apply hf

theorem one_site_corner_certificate (p : Params) (hp : Valid p)
    (f : Outcome → ℝ) (L : ℝ)
    (hc : ∀ a b c d e, expected (corner a b c d e) f ≤ L) :
    expected p f ≤ L := by
  rw [corner_interpolation]
  apply interp5_le
  · constructor <;> linarith [(hp 0).1, (hp 0).2]
  · constructor <;> linarith [(hp 1).1, (hp 1).2]
  · constructor <;> linarith [(hp 2).1, (hp 2).2]
  · constructor <;> linarith [(hp 3).1, (hp 3).2]
  · constructor <;> linarith [(hp 4).1, (hp 4).2]
  · exact hc

theorem quartet_facet (p : Params) (hp : Valid p) :
    prob1 p + 2*prob2 p + prob3 p ≤ 1/2 := by
  have h := one_site_corner_certificate p hp ![0,1,2,1] (1/2) (by
    intro a b c d e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
      norm_num [corner, expected, prob0, prob1, prob2, prob3, fidelity])
  simpa [expected, mul_comm] using h

theorem prob2_nonnegative (p : Params) (hp : Valid p) : 0 ≤ prob2 p := by
  have h := expected_range p hp ![0,0,1,0] (by intro i; fin_cases i <;> norm_num)
  simpa [expected] using h.1

theorem two_site_formula (p : Params) : sample 2 p twoSiteEvent = eventRisk p := by
  simp [sample, expected, twoSiteEvent, eventRisk]
  ring

theorem two_site_other_wrong_topology (p : Params) :
    sample 2 p (fun xs => twoSiteEvent (xs.map (relabel 2))) = eventRisk p := by
  simp [sample, expected, twoSiteEvent, relabel, eventRisk]
  ring

theorem two_site_global_bound (p : Params) (hp : Valid p) : eventRisk p ≤ 1/12 := by
  have hy := prob2_nonnegative p hp
  have hc := quartet_facet p hp
  have hm := mul_nonneg hy (sub_nonneg.mpr hc)
  unfold eventRisk
  nlinarith [sq_nonneg (prob2 p-1/6)]

theorem two_site_corner_bound (a b c d e : Bool) :
    eventRisk (corner a b c d e) ≤ 5/64 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    norm_num [eventRisk, corner, prob1, prob2, prob3, fidelity]

theorem two_site_corner_attainment : eventRisk (corner false true false true true) = 5/64 := by
  norm_num [eventRisk, corner, prob1, prob2, prob3, fidelity]

theorem two_site_attainment :
    Valid witness ∧ prob0 witness = 2/3 ∧ prob1 witness = 1/12 ∧
      prob2 witness = 1/6 ∧ prob3 witness = 1/12 ∧ eventRisk witness = 1/12 := by
  constructor
  · intro i; fin_cases i <;> norm_num [witness]
  · norm_num [witness, prob0, prob1, prob2, prob3, eventRisk, fidelity]

theorem two_site_corner_failure :
    eventRisk witness > 5/64 ∧ eventRisk witness / (5/64) = 16/15 := by
  norm_num [eventRisk, witness, prob1, prob2, prob3, fidelity]

theorem sharp_slope_identity (h : ℝ) :
    prob1 sharpCorner-prob1 (nearCorner h) = 3*h-8*h^2+8*h^3-2*h^4 := by
  simp [prob1, sharpCorner, nearCorner, fidelity]
  ring

theorem sharp_lipschitz_witness (c : ℝ) (hc : c < 3) :
    ∃ h : ℝ, 0 < h ∧ Valid (nearCorner h) ∧ Valid sharpCorner ∧
      Close (nearCorner h) sharpCorner h ∧
      c*h < prob1 sharpCorner-prob1 (nearCorner h) := by
  let h : ℝ := min (1/4) ((3-c)/16)
  have hh0 : 0 < h := lt_min (by norm_num) (by linarith)
  have hh1 : h ≤ 1/4 := min_le_left _ _
  have hh2 : h ≤ (3-c)/16 := min_le_right _ _
  refine ⟨h,hh0,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> simp [nearCorner] <;> constructor <;> linarith
  · intro i; fin_cases i <;> norm_num [sharpCorner]
  · intro i; fin_cases i <;> norm_num [nearCorner,sharpCorner] <;> rw [abs_le] <;> constructor <;> linarith
  · rw [sharp_slope_identity]
    have hq : 0 ≤ h^3*(8-2*h) := mul_nonneg (by positivity) (by linarith)
    have hgap : 0 < h*((3-c)-8*h) := mul_pos hh0 (by linarith)
    nlinarith

theorem round_interval (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1/2) :
    let z := round (2*(m : ℝ)*x)
    0 ≤ z ∧ z ≤ (m : ℤ) ∧
      (0 ≤ (z : ℝ)/(2*(m : ℝ)) ∧ (z : ℝ)/(2*(m : ℝ)) ≤ 1/2) ∧
      |x-(z : ℝ)/(2*(m : ℝ))| ≤ 1/(4*(m : ℝ)) := by
  dsimp
  let z := round (2*(m : ℝ)*x)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hden : 0 < 2*(m : ℝ) := by positivity
  have habs : |2*(m : ℝ)*x-(z : ℝ)| ≤ 1/2 := abs_sub_round _
  have hb := abs_le.mp habs
  have hz0 : 0 ≤ z := by
    by_contra h
    have hz : z ≤ -1 := by omega
    have hzR : (z : ℝ) ≤ -1 := by exact_mod_cast hz
    nlinarith [mul_nonneg hmR.le hx.1]
  have hzm : z ≤ (m : ℤ) := by
    by_contra h
    have hz : (m : ℤ)+1 ≤ z := by omega
    have hzR : (m : ℝ)+1 ≤ (z : ℝ) := by exact_mod_cast hz
    nlinarith [mul_nonneg hmR.le (sub_nonneg.mpr hx.2)]
  have hz0R : 0 ≤ (z : ℝ) := by exact_mod_cast hz0
  have hzmR : (z : ℝ) ≤ (m : ℝ) := by exact_mod_cast hzm
  refine ⟨hz0,hzm,⟨div_nonneg hz0R hden.le,?_⟩,?_⟩
  · apply (div_le_iff₀ hden).2
    nlinarith
  · have heq : x-(z : ℝ)/(2*(m : ℝ)) =
        (2*(m : ℝ)*x-(z : ℝ))/(2*(m : ℝ)) := by field_simp [ne_of_gt hmR] <;> ring
    rw [heq,abs_div,abs_of_pos hden]
    calc
      _ ≤ (1/2)/(2*(m : ℝ)) := div_le_div_of_nonneg_right habs hden.le
      _ = 1/(4*(m : ℝ)) := by field_simp [ne_of_gt hmR] <;> ring

theorem rounded_grid (m : ℕ) (hm : 0 < m) (p : Params) (hp : Valid p) :
    Grid m (rounded m p) ∧ Valid (rounded m p) ∧
      Close p (rounded m p) (1/(4*(m : ℝ))) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    have h := round_interval m hm (p i) (hp i)
    exact ⟨round (2*(m : ℝ)*p i),h.1,h.2.1,rfl⟩
  · intro i
    exact (round_interval m hm (p i) (hp i)).2.2.1
  · intro i
    exact (round_interval m hm (p i) (hp i)).2.2.2

theorem grid_risk_extension (n m : ℕ) (hm : 0 < m)
    (f : List Outcome → ℝ) (hf : ∀ xs, 0 ≤ f xs ∧ f xs ≤ 1)
    (a : ℝ) (hg : ∀ q, Grid m q → Valid q → sample n q f ≤ a)
    (p : Params) (hp : Valid p) : sample n p f ≤ a + delta n m := by
  rcases rounded_grid m hm p hp with ⟨hgrid,hvalid,hclose⟩
  have h := sample_supnorm n p (rounded m p) hp hvalid _ hclose f hf
  have hr := hg _ hgrid hvalid
  have hupper := (le_abs_self (sample n p f-sample n (rounded m p) f)).trans h
  have heq : 3*(n : ℝ)*(1/(4*(m : ℝ))) = delta n m := by unfold delta; ring
  rw [heq] at hupper
  linarith

end QuartetDesign
