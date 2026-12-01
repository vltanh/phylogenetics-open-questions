import Mathlib

noncomputable section
namespace WaldCorner
open Set
abbrev Tri := Fin 3 → ℝ

/-- Off-diagonal correlations in the order 01,02,12. -/
def cov (x : Tri) (i j : Fin 3) : ℝ :=
  if i=j then 1 else if i=0 ∨ j=0 then (if i=1 ∨ j=1 then x 0 else x 1) else x 2

def FourPoint (x : Tri) := ∀ i j k l : Fin 3,
  min (cov x i k * cov x j l) (cov x i l * cov x j k) ≤ cov x i j * cov x k l

def Valid (x : Tri) := (∀ i, x i∈Ico 0 1) ∧
  x 1*x 2≤x 0 ∧ x 0*x 2≤x 1 ∧ x 0*x 1≤x 2

theorem valid_iff_fourPoint (x : Tri) :
    Valid x ↔ (∀ i, x i ∈ Ico 0 1) ∧ FourPoint x := by
  constructor
  · rintro ⟨box,a,b,c⟩
    refine ⟨box,?_⟩
    have h (i : Fin 3) : x i*x i≤1 := mul_le_one₀ (box i).2.le (box i).1 (box i).2.le
    intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [cov,Fin.isValue,mul_comm,min_le_iff] <;> first | exact h _ | assumption
  · rintro ⟨box,p⟩
    have a := p 0 1 2 2
    have b := p 0 2 1 1
    have c := p 1 2 0 0
    have n01 : (0:Fin 3)≠1 := by decide
    have n02 : (0:Fin 3)≠2 := by decide
    have n12 : (1:Fin 3)≠2 := by decide
    norm_num [cov,n01,n02,n12,n01.symm,n02.symm,n12.symm,mul_comm] at a b c
    exact ⟨box,by linarith,by linarith,by linarith⟩

def sq (x : Tri) := x 0^2+x 1^2+x 2^2
def rad (x : Tri) := Real.sqrt (sq x)
def gap (x y : Tri) := rad (x-y)
def centre (r : ℝ) : Tri := fun _ => r/3
def blend (x y : Tri) (u : ℝ) : Tri := fun i => (1-u)*x i+u*y i

theorem sq_nonneg (x : Tri) : 0 ≤ sq x := by unfold sq; positivity
theorem rad_sq (x : Tri) : (rad x)^2=sq x := Real.sq_sqrt (sq_nonneg x)
theorem rad_nonneg (x : Tri) : 0≤rad x := Real.sqrt_nonneg _
@[simp] theorem rad_zero : rad (0:Tri)=0 := by simp [rad,sq]
theorem rad_zero_iff (x : Tri) : rad x=0 ↔ x=0 := by
  constructor
  · intro eq
    have h := rad_sq x
    simp [eq,sq] at h
    funext i
    have f {z : ℝ} (hz : z^2≤0) : z=0 := by rcases eq_or_ne z 0 with e|e; exact e; linarith [sq_pos_of_ne_zero e]
    fin_cases i <;> first | change x 0=0 | change x 1=0 | change x 2=0
    all_goals apply f; nlinarith [_root_.sq_nonneg (x 0),_root_.sq_nonneg (x 1),_root_.sq_nonneg (x 2)]
  · rintro rfl; exact rad_zero
theorem continuous_rad : Continuous rad := by unfold rad sq; fun_prop

theorem coord_le (x : Tri) (i : Fin 3) : x i ≤ rad x := by
  have h := rad_sq x
  have p := rad_nonneg x
  unfold sq at h
  fin_cases i <;> first | change x 0≤rad x | change x 1≤rad x | change x 2≤rad x
  all_goals apply le_of_sq_le_sq _ p; nlinarith [_root_.sq_nonneg (x 0),_root_.sq_nonneg (x 1),_root_.sq_nonneg (x 2)]

theorem affine_triangle {u c x y z : ℝ} (hu : u∈Icc 0 1) (hc : c∈Icc 0 1)
    (hy : 0≤y) (hz : 0≤z) (hl : y+z≤1) (h : y*z≤x) :
    ((1-u)*y+u*c)*((1-u)*z+u*c) ≤ (1-u)*x+u*c := by
  have v : 0≤1-u := sub_nonneg.mpr hu.2
  have w : 0≤ 1-(1-u)*(y+z)-u*c := by
    nlinarith [mul_nonneg v (sub_nonneg.mpr hl),mul_nonneg hu.1 (sub_nonneg.mpr hc.2)]
  nlinarith [mul_nonneg v (sub_nonneg.mpr h),mul_nonneg (mul_nonneg hu.1 v) (mul_nonneg hy hz),
    mul_nonneg (mul_nonneg hu.1 hc.1) w]

theorem centre_segment_valid {x : Tri} (hx : Valid x) {r : ℝ} (hr : rad x=r)
    (small : r≤1/2) {u : ℝ} (hu : u∈Icc 0 1) : Valid (blend x (centre r) u) := by
  obtain ⟨box,a,b,c⟩ := hx
  have pr : 0≤r := hr ▸ rad_nonneg x
  have up (i : Fin 3) : x i ≤ r := hr ▸ coord_le x i
  have cr : r/3∈Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have wu : 0≤1-u := sub_nonneg.mpr hu.2
  refine ⟨fun i => ⟨add_nonneg (mul_nonneg wu (box i).1) (mul_nonneg hu.1 cr.1),?_⟩,?_,?_,?_⟩
  · change (1-u)*x i+u*(r/3)<1
    nlinarith [mul_nonneg wu (sub_nonneg.mpr (up i)),mul_nonneg hu.1 pr]
  · exact affine_triangle hu cr (box 1).1 (box 2).1 (by linarith [up 1,up 2]) a
  · exact affine_triangle hu cr (box 0).1 (box 2).1 (by linarith [up 0,up 2]) b
  · exact affine_triangle hu cr (box 0).1 (box 1).1 (by linarith [up 0,up 1]) c

theorem centre_gap {x : Tri} (nn : ∀i, 0≤x i) : (gap x (centre (rad x)))^2 ≤ (2/3:ℝ)*(rad x)^2 := by
  let r := rad x
  have pp := rad_nonneg x
  have s := rad_sq x
  unfold sq at s
  have total : rad x≤x 0+x 1+x 2 := by
    nlinarith [mul_nonneg (nn 0) (nn 1),mul_nonneg (nn 0) (nn 2),mul_nonneg (nn 1) (nn 2),nn 0,nn 1,nn 2]
  rw [gap,rad_sq]
  simp [sq,centre]
  nlinarith [mul_nonneg pp (sub_nonneg.mpr total)]

theorem segment_box {x : Tri} (hx : Valid x) {r : ℝ} (hr : rad x=r)
    {u : ℝ} (hu : u∈Icc 0 1) (i : Fin 3) : blend x (centre r) u i∈Icc 0 r := by
  have p : 0≤r := hr ▸ rad_nonneg x
  have hi : x i ≤ r := hr ▸ coord_le x i
  have q : 0≤1-u := sub_nonneg.mpr hu.2
  constructor
  · exact add_nonneg (mul_nonneg q (hx.1 i).1) (mul_nonneg hu.1 (by simp [centre]; positivity))
  · change (1-u)*x i+u*(r/3)≤r
    nlinarith [mul_nonneg q (sub_nonneg.mpr hi),mul_nonneg hu.1 p]

/-- A single surviving pair attains the common-centre Euclidean bound;
no different equicorrelation centre improves it uniformly. -/
def onePair (r : ℝ) : Tri := ![r,0,0]
theorem onePair_valid {r : ℝ} (hr : r∈Ico 0 1) : Valid (onePair r) := by
  refine ⟨fun i => ?_,?_,?_,?_⟩
  · fin_cases i <;> simp [onePair,Fin.isValue,hr]
  all_goals simp [onePair,hr.1]

theorem onePair_gap (r c : ℝ) :
    (gap (onePair r) (fun _ => c))^2=(2/3:ℝ)*r^2+3*(c-r/3)^2 := by
  rw [gap,rad_sq]
  simp [onePair,sq]
  ring

end WaldCorner
