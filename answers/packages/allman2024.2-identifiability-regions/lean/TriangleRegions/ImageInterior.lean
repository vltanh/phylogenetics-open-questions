module

public import TriangleRegions.CornerShift

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical
open Filter Set Topology

namespace Values

variable {d : Values} {p : Params} {r t ε : ℝ} {m : Mode}

theorem feasible.single_rise (h : d.feasible r .allowed)
    (e : d.ratios.E₁ r ≠ 0 ∨ d.ratios.E₂ r ≠ 0) : ∃ᶠ t in 𝓝 r, d.feasible t .strict := by
  have sep : ¬ collision d.ratios.edge r := by
    intro j
    have n := ne_of_gt (show 0 < d.ratios.N₁ r from h.2.1.2.1)
    have k := ne_of_gt (show 0 < d.ratios.N₂ r from h.2.1.2.2.2.1)
    have y := h.2.1.1.corners j
    unfold Ratio.corner at y
    tauto
  have x := positive_near (show 0 < d.J r from h.2.2.1)
    (show ContinuousAt d.J r by unfold J Ratio.D Ratio.A; fun_prop)
  have y := positive_near (show 0 < d.Y r from h.2.2.2.1)
    (show ContinuousAt d.Y r by unfold Y; fun_prop)
  have z := positive_near (show 0 < d.Z r from h.2.2.2.2)
    (show ContinuousAt d.Z r by unfold Z Ratio.A; fun_prop)
  exact ((h.2.1.perturb sep).and_eventually (x.and (y.and z))).mono fun _ k => ⟨h.1,k⟩

theorem feasible.single (h : d.feasible r .allowed)
    (e : d.ratios.E₁ r ≠ 0 ∨ d.ratios.E₂ r ≠ 0) : d.attainable .strict := by
  exact (chart _ _).mpr (h.single_rise e).exists

def tilt (d : Values) (r ε : ℝ) : Values :=
  let x := d.x/(1-(1+r/2)*ε)
  let v := d.ratios.tilt r ε
  (x,d.y,d.z,(1+v.a)*x*d.y,(1+v.b)*x*d.z,d.yz)

theorem tilt_ratios (h : d.pos) (l : 0 < 1-(1+r/2)*ε) :
    (d.tilt r ε).ratios = d.ratios.tilt r ε := by
  have x := div_pos h.1 l
  have y := h.2.1
  have z := h.2.2.1
  let w := d.ratios.tilt r ε
  change (((1+w.a)*(d.x/(1-(1+r/2)*ε))*d.y)/((d.x/(1-(1+r/2)*ε))*d.y)-1,
    ((1+w.b)*(d.x/(1-(1+r/2)*ε))*d.z)/((d.x/(1-(1+r/2)*ε))*d.z)-1,w.u) = (w.a,w.b,w.u)
  rw [mul_assoc,mul_div_cancel_right₀ _ (mul_pos x y).ne',add_sub_cancel_left,
    mul_assoc,mul_div_cancel_right₀ _ (mul_pos x z).ne',add_sub_cancel_left]

theorem tilt_exists (r : ℝ) (h : d.pos) (i : d ∈ interior {e : Values | e.attainable .allowed}) :
    ∃ ε t, 0 < ε ∧ 0 < 1-(1+r/2)*ε ∧ (d.tilt r ε).feasible t .allowed := by
  have c : ContinuousAt (d.tilt r) 0 := by
    unfold tilt Ratio.tilt Ratio.a Ratio.b
    fun_prop (disch := norm_num)
  have z : d.tilt r 0 = d := by
    apply determined h
    · change d.x/(1-(1+r/2)*0) = d.x
      ring
    · rfl
    · rfl
    rw [tilt_ratios h (by norm_num)]
    simp [Ratio.tilt,Ratio.a,Ratio.b,Ratio.u]
  have j := c.eventually (eventually_mem_set.mpr
    (show {e : Values | e.attainable .allowed} ∈ 𝓝 (d.tilt r 0) by
      rw [z];exact mem_interior_iff_mem_nhds.mp i))
  have k : ∀ᶠ ε in 𝓝 (0:ℝ), 0 < 1-(1+r/2)*ε :=
    positive_near (by norm_num) (by fun_prop)
  obtain ⟨ε,e,l,b⟩ := ((eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)).and
    ((k.and j).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨t,s⟩ := (chart _ _).mp b
  exact ⟨ε,t,e,l,s⟩

theorem double_stems (s : d.feasible r .allowed) (a : 0 < d.ratios.a)
    (later : 2*r < t) (x : 0 < d.J t) (z : 0 < d.Z t) :
    0 < d.J (2*r) ∧ 0 < d.Y (2*r) ∧ 0 < d.Z (2*r) := by
  have j : 0 < d.J r := s.2.2.1
  have y : 0 < d.Y r := s.2.2.2.1
  have u := s.2.1.1.1.1
  have o := s.2.1.1.2.1
  have p := s.1.1
  have w := s.1.2.2.1
  have i := sub_pos.mpr later
  have k : 0 < t-r := by linarith
  refine ⟨?_,?_,?_⟩
  · apply pos_of_mul_pos_right (a:=t-r) _ k.le
    rw [show (t-r)*d.J (2*r) = (t-2*r)*d.J r+r*d.J t+
        d.x*d.ratios.a*d.ratios.u*r*(t-2*r)*(t-r) by
      unfold J Ratio.D Ratio.A
      ring]
    positivity
  · unfold Y at y ⊢
    linarith [s.1.2.1]
  unfold Z Ratio.A at z ⊢
  linarith [mul_pos (mul_pos w u) i]

theorem feasible.upper_strict (h : d.feasible r .allowed)
    (i : d ∈ interior {e : Values | e.attainable .allowed})
    (small : d.ratios.u*r^2 ≤ 1) : d.attainable .strict := by
  by_cases j : d.ratios.E₁ r ≠ 0 ∨ d.ratios.E₂ r ≠ 0
  · exact h.single j
  push Not at j
  have s := h.2.1.1
  obtain ⟨aT,bT⟩ := Ratio.upper_corner s j.1 j.2
  have o := s.2.1
  have u := s.1.1
  have T : 0 < d.ratios.T r := by unfold Ratio.T; positivity
  have a : 0 < d.ratios.a := pos_of_mul_pos_left (aT.symm ▸ u) T.le
  have b : 0 < d.ratios.b := pos_of_mul_pos_left (by rw [bT]; positivity) T.le
  obtain ⟨ε,t,e,l,k⟩ := tilt_exists r h.1 i
  have v := k.2.1
  have p := v.1.2.1
  rw [tilt_ratios h.1 l] at v
  have x : 0 < d.J t := by
    have q : 0 < (d.tilt r ε).J t := k.2.2.1
    unfold J at q ⊢
    rw [tilt_ratios h.1 l] at q
    change 0 < d.ratios.u*t-d.x/(1-(1+r/2)*ε)*(d.ratios.tilt r ε).D t at q
    have m := mul_lt_mul_of_pos_left (Ratio.tilt_lower s a b e p) h.1.1
    rw [div_mul_eq_mul_div,sub_pos,div_lt_iff₀ l] at q
    apply sub_pos.mpr
    apply (mul_lt_mul_iff_left₀ l).mp
    linarith
  have z : 0 < d.Z t := by
    have q : 0 < (d.tilt r ε).Z t := k.2.2.2.2
    unfold Z at q
    rw [tilt_ratios h.1 l] at q
    exact q
  rcases Ratio.tilt_gap s a e p v aT bT with left|right
  · have n := lt_trans (show 0 < (d.ratios.tilt r ε).N₁ t from v.2.1)
      (Ratio.tilt_N s a e p left.le)
    exact (chart _ _).mpr ⟨t,h.1,Ratio.before_half s aT bT p left n,x,k.2.2.2.1,z⟩
  obtain ⟨f,g⟩ := Ratio.double_witness s aT bT small
  exact feasible.single ⟨h.1,f,double_stems h a right x z⟩ (.inr g.ne')

end Values

end TriangleRegions
