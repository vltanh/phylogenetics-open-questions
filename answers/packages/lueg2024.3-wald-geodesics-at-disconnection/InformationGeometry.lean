import WaldCorner

noncomputable section
namespace WaldCorner
open Finset Matrix Set
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def covariance (x : Tri) : Mat := Matrix.of (cov x)
def displacement (x : Tri) : Mat := covariance x-1
theorem cov_symm (x : Tri) : Matrix.IsHermitian (covariance x) := by
  apply Matrix.IsHermitian.ext
  intro i j
  change cov x j i=cov x i j
  simp [cov,or_comm,eq_comm]

def rotate (U : Matrix.unitaryGroup (Fin 3) ℝ) (H : Mat) : Mat := star (U : Mat)*H*(U : Mat)
def froSq (H : Mat) : ℝ := (star H*H).trace
theorem froSq_entries (H : Mat) : froSq H=∑i,∑j, (H i j)^2 := by
  unfold froSq Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.star_apply,star_trivial,sq]
  rw [Finset.sum_comm]
  simp only [pow_two]

theorem froSq_rotate (U : Matrix.unitaryGroup (Fin 3) ℝ) (H : Mat) :
    froSq (rotate U H)=froSq H := by
  have cancel : (U:Mat)*star (U:Mat)=1 := unitary.coe_mul_star_self U
  unfold froSq rotate
  simp only [Matrix.star_mul,star_star]
  calc
    _ = ((star (U:Mat)) * (star H * ((U:Mat)*star (U:Mat)) * H) * (U:Mat)).trace := by
      congr 1; noncomm_ring
    _ = ((star (U:Mat)) * (star H * H) * (U:Mat)).trace := by rw [cancel,mul_one]
    _ = _ := by rw [Matrix.trace_mul_cycle,cancel,one_mul]

theorem froSq_displacement (x : Tri) : froSq (displacement x)=2*sq x := by
  rw [froSq_entries]
  have n01 : (0:Fin 3)≠1 := by decide
  have n02 : (0:Fin 3)≠2 := by decide
  have n12 : (1:Fin 3)≠2 := by decide
  simp [Fin.sum_univ_three,sq,displacement,covariance,cov,n01,n02,n12,n01.symm,n02.symm,n12.symm, Matrix.one_apply]
  ring

theorem froSq_diagonal (v : Fin 3 → ℝ) : froSq (Matrix.diagonal v)=∑i,(v i)^2 := by
  rw [froSq_entries]
  simp [Matrix.diagonal_apply,ite_pow]

def eig (x : Tri) := (cov_symm x).eigenvalues
def basisU (x : Tri) := (cov_symm x).eigenvectorUnitary

theorem eig_deviation (x : Tri) : (∑i, (eig x i-1)^2)=2*sq x := by
  have e : rotate (basisU x) (covariance x)=Matrix.diagonal (eig x) := by
    simpa [rotate,basisU,eig,Function.comp_def] using (cov_symm x).star_mul_self_mul_eq_diagonal
  have h : rotate (basisU x) (displacement x)=Matrix.diagonal (fun i => eig x i-1) := by
    unfold rotate displacement
    simp only [mul_sub,sub_mul,mul_one,unitary.coe_star_mul_self]
    change rotate (basisU x) (covariance x)-1=_
    rw [e]
    ext i j; by_cases q : i=j <;> simp [Matrix.diagonal_apply,q,Matrix.one_apply]
  rw [←froSq_diagonal,←h,froSq_rotate,froSq_displacement]

theorem eig_close {x : Tri} (box : ∀i, x i∈Icc 0 (1/100:ℝ)) (i : Fin 3) :
    eig x i∈Icc (97/100:ℝ) (103/100:ℝ) := by
  have p (j : Fin 3) : (x j)^2≤(1/100:ℝ)^2 := by
    exact sq_le_sq' (by linarith [(box j).1]) (box j).2
  have one : (eig x i-1)^2 ≤ ∑j, (eig x j-1)^2 :=
    Finset.single_le_sum (f:=fun j => (eig x j-1)^2) (fun j _ => _root_.sq_nonneg _) (mem_univ i)
  rw [eig_deviation,sq] at one
  have abs : |eig x i-1|≤(3/100:ℝ) := by
    have sqbound : (eig x i-1)^2≤(3/100:ℝ)^2 := by nlinarith [p 0,p 1,p 2]
    exact abs_le_of_sq_le_sq sqbound (by norm_num)
  obtain ⟨l,r⟩ := abs_le.mp abs
  constructor <;> linarith

theorem scalar_log_lower {z : ℝ} (hz : z∈Icc (97/100:ℝ) (103/100:ℝ)) :
    (19/20:ℝ)^2*(z-1)^2≤(Real.log z)^2 := by
  have pos : 0<z := by linarith [hz.1]
  have up := Real.log_le_sub_one_of_pos pos
  have low := Real.one_sub_inv_le_log_of_pos pos
  by_cases h : z≤1
  · have h1 : (19/20:ℝ)*(1-z)≤ -Real.log z := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ -Real.log z+(19/20:ℝ)*(1-z) by linarith)]
  · have z1 : 1<z := lt_of_not_ge h
    have lb : (z-1)/z≤Real.log z := by
      calc (z-1)/z=1-z⁻¹ := by field_simp
           _ ≤ _ := low
    have comp : (19/20:ℝ)*(z-1)≤(z-1)/z := by
      apply (le_div_iff₀ pos).mpr
      nlinarith [mul_nonneg (show 0≤z-1 by linarith) (show 0≤1-(19/20:ℝ)*z by linarith [hz.2])]
    have h1 := comp.trans lb
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ Real.log z+(19/20:ℝ)*(z-1) by linarith)]

def ambientRadius (x : Tri) := Real.sqrt ((∑i, (Real.log (eig x i))^2)/2)
def informationSpeed (x h : Tri) := Real.sqrt ((∑i,∑j,
  (rotate (basisU x) (displacement h) i j)^2/(eig x i*eig x j))/2)

theorem ambientRadius_lower {x : Tri} (hx : Valid x) (small : rad x≤1/100) :
    (19/20:ℝ)*rad x≤ambientRadius x := by
  have box (i : Fin 3) : x i∈Icc 0 (1/100:ℝ) := ⟨(hx.1 i).1,(coord_le x i).trans small⟩
  have bounds := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => scalar_log_lower (eig_close box i))
  rw [←Finset.mul_sum,eig_deviation,←rad_sq] at bounds
  unfold ambientRadius
  apply (Real.le_sqrt (mul_nonneg (by norm_num) (rad_nonneg x)) (by positivity)).mpr
  nlinarith

theorem informationSpeed_upper {x : Tri} (box : ∀i, x i∈Icc 0 (1/100:ℝ)) (h : Tri) :
    informationSpeed x h≤(21/20:ℝ)*rad h := by
  let R := rotate (basisU x) (displacement h)
  have le (i j : Fin 3) : R i j^2/(eig x i*eig x j) ≤ (21/20:ℝ)^2*R i j^2 := by
    have ei := (eig_close box i).1
    have ej := (eig_close box j).1
    have pos : 0<eig x i*eig x j := mul_pos (by linarith) (by linarith)
    apply (div_le_iff₀ pos).mpr
    have prod : (97/100:ℝ)^2≤eig x i*eig x j := by
      rw [pow_two]; exact mul_le_mul ei ej (by norm_num) (by linarith)
    nlinarith [mul_nonneg (_root_.sq_nonneg (R i j)) (show 0≤(21/20:ℝ)^2*(eig x i*eig x j)-1 by linarith)]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => le i j))
  simp_rw [←Finset.mul_sum] at total
  rw [←froSq_entries,froSq_rotate,froSq_displacement,←rad_sq] at total
  unfold informationSpeed
  apply (Real.sqrt_le_left (mul_nonneg (by norm_num) (rad_nonneg h))).mpr
  change (∑i, ∑j, R i j^2/(eig x i*eig x j))/2≤_
  nlinarith

/-- The two source length facts used here are the unrestricted SPD lower
bound, and the upper bound by the supremum of the information speed of an
admissible affine segment. All distances and speeds are divided by sqrt 2. -/
structure IntrinsicDistance (D : Tri → Tri → ℝ) : Prop where
  triangle : ∀ x y z, Valid x → Valid y → Valid z → D x z≤D x y+D y z
  symmetry : ∀ x y, Valid x → Valid y → D x y=D y x
  ambient : ∀ x, Valid x → ambientRadius x≤D x 0
  affine : ∀ x y C, (∀ u∈Icc (0:ℝ) 1, Valid (blend x y u)) →
    (∀ u∈Icc (0:ℝ) 1, informationSpeed (blend x y u) (x-y) ≤ C) → D x y≤C

theorem intrinsic_is_local {D : Tri → Tri → ℝ} (H : IntrinsicDistance D) : LocalInformation D where
  triangle := H.triangle
  symmetry := H.symmetry
  radial := fun x hx h => (ambientRadius_lower hx h).trans (H.ambient x hx)
  chord := fun x y valid box => H.affine x y _ valid
    (fun u hu => informationSpeed_upper (box u hu) (x-y))

theorem three_taxon_intrinsic {D : Tri → Tri → ℝ} (H : IntrinsicDistance D)
    {g : ℝ → Tri} {a t b : ℝ} (at' : a<t) (tb : t<b)
    (con : ContinuousOn g (Icc a b)) (valid : ∀s∈Icc a b, Valid (g s))
    (geod : ∀ s∈Icc a b, ∀ u∈Icc a b, s≤u → D (g s) (g u)=u-s) :
    g t≠0 := no_interior_apex (intrinsic_is_local H) at' tb con valid geod

end WaldCorner
