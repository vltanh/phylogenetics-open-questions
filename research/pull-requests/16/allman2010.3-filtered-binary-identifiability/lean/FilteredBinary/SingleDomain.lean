module

public import FilteredBinary.SingleFiber

@[expose] public section

noncomputable section

namespace FilteredBinary.Single

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- The ten affine faces of the positive single-cherry chart. -/
def affineFaces (R S T H D K z w : ℝ) : Fin 10 → ℝ :=
  ![z-1, w-1, z-S, w-R+D, w-R-D,
    R*z+S*w-R*S-T-K+S*D,
    (T+H+K+S*D)*z-S*(T+K)-w+R-D,
    (T+K-H)*w+(D*(R+D)-1)*z+S-(R+D)*(T+K),
    (1-D)*w-R, (1+D)*w-R]

/-- Exact affine inequalities for an already compatible chart. -/
theorem chart_interior_iff_affine (R S T H D K z w : ℝ)
    (hz : 1 < z) (hw : 1 < w) (hrel : H=S*w-R*z)
    (hcompat : Compatible (chart R S T D K z w)) :
    Interior (chart R S T D K z w) ↔
      ∀ i : Fin 10, 0 < affineFaces R S T H D K z w i := by
  let p := chart R S T D K z w
  have hz1 : 0 < z+1 := by linarith
  have hw1 : 0 < w+1 := by linarith
  have hzn : z+1 ≠ 0 := ne_of_gt hz1
  have hwn : w+1 ≠ 0 := ne_of_gt hw1
  have hx0 : 0 < p.x := div_pos (by linarith) hz1
  have hy0 : 0 < p.y := div_pos (by linarith) hw1
  have hx1 : p.x < 1 := (div_lt_one hz1).2 (by linarith)
  have hy1 : p.y < 1 := (div_lt_one hw1).2 (by linarith)
  have ha : 0 < p.A ↔ 0 < affineFaces R S T H D K z w 2 :=
    div_pos_iff_of_pos_right hz1
  have hc : 0 < p.C ↔ 0 < affineFaces R S T H D K z w 3 :=
    div_pos_iff_of_pos_right hw1
  have hf : 0 < p.F ↔ 0 < affineFaces R S T H D K z w 4 :=
    div_pos_iff_of_pos_right hw1
  have ec : p.B-p.A*p.C = affineFaces R S T H D K z w 5 / ((z+1)*(w+1)) := by
    dsimp [p,chart,affineFaces]
    field_simp [hzn,hwn]
    ring
  have eu : p.x*p.C-p.A*p.B = affineFaces R S T H D K z w 6 / ((z+1)^2*(w+1)) := by
    rw [hrel]
    dsimp [p,chart,affineFaces]
    field_simp [hzn,hwn]
    ring
  have ev : p.y*p.A-p.B*p.F = affineFaces R S T H D K z w 7 / ((z+1)*(w+1)^2) := by
    rw [hrel]
    dsimp [p,chart,affineFaces]
    field_simp [hzn,hwn]
    ring
  have ed : p.F-p.y*p.C = 2*affineFaces R S T H D K z w 8 / (w+1)^2 := by
    dsimp [p,chart,affineFaces]
    field_simp [hzn,hwn]
    ring
  have ee : p.C-p.y*p.F = 2*affineFaces R S T H D K z w 9 / (w+1)^2 := by
    dsimp [p,chart,affineFaces]
    field_simp [hzn,hwn]
    ring
  have ic : p.A*p.C < p.B ↔ 0 < affineFaces R S T H D K z w 5 := by
    rw [← sub_pos,ec,div_pos_iff_of_pos_right (mul_pos hz1 hw1)]
  have iu : p.A*p.B < p.x*p.C ↔ 0 < affineFaces R S T H D K z w 6 := by
    rw [← sub_pos,eu,div_pos_iff_of_pos_right (mul_pos (sq_pos_of_pos hz1) hw1)]
  have iv : p.B*p.F < p.y*p.A ↔ 0 < affineFaces R S T H D K z w 7 := by
    rw [← sub_pos,ev,div_pos_iff_of_pos_right (mul_pos hz1 (sq_pos_of_pos hw1))]
  have id : p.y*p.C < p.F ↔ 0 < affineFaces R S T H D K z w 8 := by
    rw [← sub_pos,ed,div_pos_iff_of_pos_right (sq_pos_of_pos hw1)]
    exact mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)
  have ie : p.y*p.F < p.C ↔ 0 < affineFaces R S T H D K z w 9 := by
    rw [← sub_pos,ee,div_pos_iff_of_pos_right (sq_pos_of_pos hw1)]
    exact mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)
  constructor
  · intro hp i
    fin_cases i
    · exact sub_pos.2 hz
    · exact sub_pos.2 hw
    · exact ha.1 hp.A_pos
    · exact hc.1 hp.C_pos
    · exact hf.1 hp.F_pos
    · exact ic.1 hp.c_lt
    · exact iu.1 hp.u_lt
    · exact iv.1 hp.v_lt
    · exact id.1 hp.d_lt
    · exact ie.1 hp.e_lt
  · intro hall
    have hA : 0 < p.A := ha.2 (hall 2)
    have hC : 0 < p.C := hc.2 (hall 3)
    have hF : 0 < p.F := hf.2 (hall 4)
    have hclt := ic.2 (hall 5)
    have hB : 0 < p.B := lt_trans (mul_pos hA hC) hclt
    have hE : 0 < p.E := by
      have heq : p.B*p.F=p.E*p.C := hcompat
      have hep : 0 < p.E*p.C := by rw [← heq]; exact mul_pos hB hF
      exact (mul_pos_iff_of_pos_right hC).1 hep
    exact ⟨hx0,hx1,hy0,hy1,hA,hB,hE,hC,hF,hclt,
      iu.2 (hall 6),iv.2 (hall 7),id.2 (hall 8),ie.2 (hall 9)⟩

def affineFace (q : Coordinates) (z : ℝ) : Fin 10 → ℝ :=
  affineFaces (r q) (s q) (t q) (h q) (delta q) (k q) z (fiberY q z)

/-- On every singular fiber, positivity is exactly ten strict affine tests. -/
theorem fiber_admissible_iff_affine (q : Coordinates) (hq : Admissible q)
    (hd : determinant q=0) (z : ℝ) :
    (Admissible (fiber q z) ∧ 1 < z ∧ 1 < fiberY q z) ↔
      ∀ i : Fin 10, 0 < affineFace q z i := by
  have hs : s q ≠ 0 := ne_of_gt (data_positive q hq).2.2
  have hr : h q=s q*fiberY q z-r q*z := by
    dsimp [fiberY]
    field_simp [hs]
    ring
  constructor
  · rintro ⟨hpoint,hz,hw⟩
    exact (chart_interior_iff_affine _ _ _ _ _ _ _ _ hz hw hr hpoint.2).1 hpoint.1
  · intro hall
    have hz : 1 < z := by have ht := hall 0; dsimp [affineFace,affineFaces] at ht; linarith
    have hw : 1 < fiberY q z := by
      have ht := hall 1
      dsimp [affineFace,affineFaces] at ht
      linarith
    have hcompat := degenerate_compatible q hq hd z hz hw
    exact ⟨⟨(chart_interior_iff_affine _ _ _ _ _ _ _ _ hz hw hr hcompat).2 hall,hcompat⟩,hz,hw⟩

theorem affineFace_interpolation (q : Coordinates) (a b θ : ℝ) (i : Fin 10) :
    affineFace q ((1-θ)*a+θ*b) i =
      (1-θ)*affineFace q a i+θ*affineFace q b i := by
  fin_cases i <;> dsimp [affineFace,affineFaces,fiberY] <;> ring

/-- Slopes and intercepts can be read from the face values at zero and one. -/
theorem affineFace_linear (q : Coordinates) (z : ℝ) (i : Fin 10) :
    affineFace q z i =
      (affineFace q 1 i-affineFace q 0 i)*z+affineFace q 0 i := by
  have heq := affineFace_interpolation q 0 1 z i
  simp only [mul_zero,zero_add,mul_one] at heq
  rw [heq]
  ring

theorem fiber_domain_isOpen (q : Coordinates) (hq : Admissible q)
    (hd : determinant q=0) :
    IsOpen {z : ℝ | Admissible (fiber q z) ∧ 1 < z ∧ 1 < fiberY q z} := by
  have heq : {z : ℝ | Admissible (fiber q z) ∧ 1 < z ∧ 1 < fiberY q z} =
      ⋂ i : Fin 10, {z : ℝ | 0 < affineFace q z i} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    exact fiber_admissible_iff_affine q hq hd z
  rw [heq]
  apply isOpen_iInter_of_finite
  intro i
  have hc : Continuous (fun z : ℝ => affineFace q z i) := by
    have hf : (fun z : ℝ => affineFace q z i) =
        fun z : ℝ => (affineFace q 1 i-affineFace q 0 i)*z+affineFace q 0 i :=
      funext (fun z => affineFace_linear q z i)
    rw [hf]
    exact (continuous_const.mul continuous_id).add continuous_const
  exact isOpen_lt continuous_const hc

theorem fiber_domain_ordConnected (q : Coordinates) (hq : Admissible q)
    (hd : determinant q=0) :
    Set.OrdConnected {z : ℝ | Admissible (fiber q z) ∧ 1 < z ∧ 1 < fiberY q z} := by
  apply Set.ordConnected_iff.2
  intro a ha b hb _ z hz
  apply (fiber_admissible_iff_affine q hq hd z).2
  have ha' := (fiber_admissible_iff_affine q hq hd a).1 ha
  have hb' := (fiber_admissible_iff_affine q hq hd b).1 hb
  intro i
  have hai := ha' i
  have hbi := hb' i
  rw [affineFace_linear] at hai hbi ⊢
  rcases le_total 0 (affineFace q 1 i-affineFace q 0 i) with hs | hs
  · have hm := mul_le_mul_of_nonneg_left hz.1 hs
    linarith
  · have hm := mul_le_mul_of_nonpos_left hz.2 hs
    linarith

theorem fiber_domain_nonempty (q : Coordinates) (hq : Admissible q) :
    {z : ℝ | Admissible (fiber q z) ∧ 1 < z ∧ 1 < fiberY q z}.Nonempty := by
  refine ⟨X q,?_,X_gt_one q hq,?_⟩
  · rw [fiber_at_X q hq]
    exact hq
  · rw [fiberY_at_X q hq]
    exact Y_gt_one q hq

theorem linear_pos_iff_bounds (m b z : ℝ) :
    0 < m*z+b ↔ (0 < m → -b/m < z) ∧ (m < 0 → z < -b/m) ∧ (m=0 → 0 < b) := by
  constructor
  · intro hpos
    refine ⟨?_,?_,?_⟩
    · intro hm
      apply (div_lt_iff₀ hm).2
      nlinarith
    · intro hm
      apply (lt_div_iff_of_neg hm).2
      nlinarith
    · intro hm
      simpa [hm] using hpos
  · rintro ⟨hp,hn,hzero⟩
    rcases lt_trichotomy m 0 with hm | hm | hm
    · have ht := (lt_div_iff_of_neg hm).1 (hn hm)
      nlinarith
    · simpa [hm] using hzero hm
    · have ht := (div_lt_iff₀ hm).1 (hp hm)
      nlinarith

/-- Exact strict lower/upper bounds; zero slopes impose only an intercept test. -/
theorem fiber_domain_bounds (q : Coordinates) (hq : Admissible q)
    (hd : determinant q=0) (z : ℝ) :
    (Admissible (fiber q z) ∧ 1 < z ∧ 1 < fiberY q z) ↔
      ∀ i : Fin 10,
        let m := affineFace q 1 i-affineFace q 0 i
        let b := affineFace q 0 i
        (0 < m → -b/m < z) ∧ (m < 0 → z < -b/m) ∧ (m=0 → 0 < b) := by
  rw [fiber_admissible_iff_affine q hq hd]
  apply forall_congr'
  intro i
  rw [affineFace_linear]
  exact linear_pos_iff_bounds _ _ _

/-- The complete positive domain is closed under interpolation, not just locally connected. -/
theorem fiber_domain_interpolation (q : Coordinates) (hq : Admissible q)
    (hd : determinant q=0) (a b θ : ℝ)
    (ha : Admissible (fiber q a) ∧ 1 < a ∧ 1 < fiberY q a)
    (hb : Admissible (fiber q b) ∧ 1 < b ∧ 1 < fiberY q b)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Admissible (fiber q ((1-θ)*a+θ*b)) ∧
      1 < (1-θ)*a+θ*b ∧ 1 < fiberY q ((1-θ)*a+θ*b) := by
  apply (fiber_admissible_iff_affine q hq hd _).2
  have ha' := (fiber_admissible_iff_affine q hq hd a).1 ha
  have hb' := (fiber_admissible_iff_affine q hq hd b).1 hb
  intro i
  rw [affineFace_interpolation]
  by_cases hzero : θ=0
  · simpa [hzero] using ha' i
  · have hpos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm hzero)
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith) (le_of_lt (ha' i))) (mul_pos hpos (hb' i))

end FilteredBinary.Single
