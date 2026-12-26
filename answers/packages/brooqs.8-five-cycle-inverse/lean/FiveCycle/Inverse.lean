import FiveCycle.Coordinates

namespace FiveCycle

theorem sums (g x y z : ℝ) :
    ca g x y z+cd g x y z = (1-y)*(3+mixed g x z) ∧
    cb g x y z+cc g x y z = (y+3)*(1-mixed g x z) := by
  constructor <;> simp only [ca, cb, cc, cd, mixed] <;> ring

theorem factorization (g x y z t : ℝ) :
    polynomial (ca g x y z+cd g x y z) (cb g x y z+cc g x y z) t =
      4*(t-y)*(t+2+mixed g x z) := by
  unfold polynomial ca cb cc cd mixed
  ring

theorem mixed_bounds (g x y z : ℝ) (h : Stochastic g x y z) :
    0 < mixed g x z ∧ mixed g x z < 1 := by
  rcases h with ⟨hg0,hg1,hx0,hx1,hy0,hy1,hz0,hz1⟩
  unfold mixed
  constructor
  · positivity
  · have h1 := mul_pos hg0 (sub_pos.mpr hx1)
    have h2 := mul_pos (sub_pos.mpr hg1) (sub_pos.mpr hz1)
    nlinarith

/-- A positive quadratic root is unique when its constant coefficient is negative. -/
theorem positive_root_unique (S T u v : ℝ) (hc : 3*S+T < 12)
    (hu : 0 < u) (hv : 0 < v)
    (hpu : polynomial S T u = 0) (hpv : polynomial S T v = 0) : u = v := by
  have hvb : 0 < 4*v+(8+S-T) := by
    by_contra! hn
    have hm := mul_nonpos_of_nonneg_of_nonpos hv.le hn
    unfold polynomial at hpv
    nlinarith
  have hsum : 0 < 4*(u+v)+(8+S-T) := by linarith
  have hprod : (u-v)*(4*(u+v)+(8+S-T)) = 0 := by
    unfold polynomial at hpu hpv
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum.ne')

/-- The formula returns the unique root in (0,1), with no generic exception. -/
theorem root_spec (S T : ℝ) (hS : 0 < S) (hc : 3*S+T < 12) :
    0 < middleRoot S T ∧ middleRoot S T < 1 ∧
    polynomial S T (middleRoot S T) = 0 := by
  have hd : 0 ≤ discriminant S T := by
    unfold discriminant
    nlinarith [sq_nonneg (8+S-T)]
  have hs := Real.sqrt_nonneg (discriminant S T)
  have hsq := Real.sq_sqrt hd
  have hlarge : 8+S-T < Real.sqrt (discriminant S T) := by
    by_contra! hle
    have hmul := mul_le_mul hle hle hs (hs.trans hle)
    unfold discriminant at hsq hmul
    nlinarith
  have hpos : 0 < middleRoot S T := by unfold middleRoot; linarith
  have hpoly : polynomial S T (middleRoot S T) = 0 := by
    unfold polynomial middleRoot discriminant at *
    nlinarith
  have hlt : middleRoot S T < 1 := by
    by_contra! hn
    have hf : 0 ≤ 4*middleRoot S T+12+S-T := by linarith
    have hm := mul_nonneg (sub_nonneg.mpr hn) hf
    unfold polynomial at hpoly
    nlinarith
  exact ⟨hpos,hlt,hpoly⟩

theorem forward_root (g x y z : ℝ) (h : Stochastic g x y z) :
    middleRoot (ca g x y z+cd g x y z) (cb g x y z+cc g x y z) = y := by
  have hm := mixed_bounds g x y z h
  have hp := positive_contrasts g x y z h
  have hy0 := h.2.2.2.2.1
  have hy1 := h.2.2.2.2.2.1
  have hc : 3*(ca g x y z+cd g x y z)+(cb g x y z+cc g x y z) < 12 := by
    have hf := factorization g x y z 0
    have hprod := mul_pos hy0 (by linarith : 0 < 2+mixed g x z)
    unfold polynomial at hf
    nlinarith
  have hr := root_spec _ _ (add_pos hp.1 hp.2.2.2) hc
  apply positive_root_unique _ _ _ _ hc hr.1 hy0 hr.2.2
  rw [factorization]
  ring

theorem mass_forward (g x y z : ℝ) (hy : y ≠ 1) (hy3 : y ≠ -3) :
    mass (cc g x y z) (cd g x y z) y = g ∧
    mass (cb g x y z) (ca g x y z) y = 1-g := by
  have h1 : 1-y ≠ 0 := sub_ne_zero.mpr hy.symm
  have h3 : y+3 ≠ 0 := fun hz => hy3 (by linarith)
  constructor <;> simp only [mass, ca, cb, cc, cd] <;> field_simp [h1,h3] <;> ring

theorem recover_forward (g x y z : ℝ) (h : Stochastic g x y z) :
    middleRoot (ca g x y z+cd g x y z) (cb g x y z+cc g x y z) = y ∧
    mass (cc g x y z) (cd g x y z) y = g ∧
    edge (cc g x y z) (cd g x y z) y = x ∧
    edge (cb g x y z) (ca g x y z) y = z := by
  have hr := forward_root g x y z h
  rcases h with ⟨hg0,hg1,hx0,hx1,hy0,hy1,hz0,hz1⟩
  have hm := mass_forward g x y z (ne_of_lt hy1) (by linarith)
  have hy3 : y+3 ≠ 0 := by linarith
  refine ⟨hr,hm.1,?_,?_⟩
  · unfold edge
    rw [hm.1]
    unfold cc
    field_simp [hg0.ne',hy3]
    <;> ring
  · unfold edge
    rw [hm.2]
    unfold cb
    field_simp [(sub_pos.mpr hg1).ne',hy3]
    <;> ring

/-- The quadratic equation is exactly complementary inheritance mass. -/
theorem balance (A B C D y : ℝ) (hy : y ≠ 1) (hy3 : y ≠ -3)
    (hp : polynomial (A+D) (B+C) y = 0) :
    mass C D y+mass B A y = 1 := by
  have h1 : 1-y ≠ 0 := sub_ne_zero.mpr hy.symm
  have h3 : y+3 ≠ 0 := fun hz => hy3 (by linarith)
  unfold polynomial at hp
  unfold mass
  field_simp [h1,h3]
  <;> nlinarith

/-- Each contrast pair has a positive mass and a stochastic edge precisely on this side. -/
theorem pair_inverse (U V y : ℝ) (hU : 0 < U) (hV : 0 < V)
    (hy0 : 0 < y) (hy1 : y < 1) (hedge : 3*U*(1-y) < V*(y+3)) :
    0 < mass U V y ∧ 0 < edge U V y ∧ edge U V y < 1 ∧
    mass U V y*(y+3)*(1-edge U V y) = U ∧
    mass U V y*(1-y)*(edge U V y+3) = V := by
  have h1 : 0 < 1-y := sub_pos.mpr hy1
  have h3 : 0 < y+3 := by linarith
  have hm : 0 < mass U V y := by unfold mass; positivity
  have hnum : U < mass U V y*(y+3) := by
    have hid : (mass U V y*(y+3)-U)*(4*(1-y)) =
        V*(y+3)-3*U*(1-y) := by
      unfold mass
      field_simp [h1.ne',h3.ne']
      <;> ring
    have hd : 0 < 4*(1-y) := by positivity
    by_contra! hn
    have hmul := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hd.le
    linarith
  have hquot0 : 0 < U/(mass U V y*(y+3)) := div_pos hU (mul_pos hm h3)
  have hquot1 : U/(mass U V y*(y+3)) < 1 := (div_lt_one (mul_pos hm h3)).2 hnum
  have hUrec : mass U V y*(y+3)*(1-edge U V y) = U := by
    unfold edge
    field_simp [hm.ne',h3.ne']
    <;> ring
  have hbal : 4*mass U V y*(1-y)*(y+3) = V*(y+3)+U*(1-y) := by
    unfold mass
    field_simp [h1.ne',h3.ne']
    <;> ring
  have hscaled := congrArg (fun t : ℝ => t*(1-y)) hUrec
  have hzero : (mass U V y*(1-y)*(edge U V y+3)-V)*(y+3) = 0 := by
    linear_combination hbal - hscaled
  have hVrec : mass U V y*(1-y)*(edge U V y+3) = V :=
    sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right h3.ne')
  exact ⟨hm,by unfold edge; linarith,by unfold edge; linarith,hUrec,hVrec⟩

/-- The complete inverse, including stochastic feasibility and every forward coordinate. -/
theorem inverse_certificate (A B C D y : ℝ) (h : Certificate A B C D y) :
    Stochastic (mass C D y) (edge C D y) y (edge B A y) ∧
    ca (mass C D y) (edge C D y) y (edge B A y) = A ∧
    cb (mass C D y) (edge C D y) y (edge B A y) = B ∧
    cc (mass C D y) (edge C D y) y (edge B A y) = C ∧
    cd (mass C D y) (edge C D y) y (edge B A y) = D := by
  rcases h with ⟨hA,hB,hC,hD,hy0,hy1,hp,hx,hz⟩
  have left := pair_inverse C D y hC hD hy0 hy1 hx
  have right := pair_inverse B A y hB hA hy0 hy1 hz
  have hb := balance A B C D y (ne_of_lt hy1) (by linarith) hp
  have hcomp : 1-mass C D y = mass B A y := by linarith
  refine ⟨⟨left.1,by linarith [right.1],left.2.1,left.2.2.1,
    hy0,hy1,right.2.1,right.2.2.1⟩,?_,?_,?_,?_⟩
  · unfold ca
    rw [hcomp]
    exact right.2.2.2.2
  · unfold cb
    rw [hcomp]
    exact right.2.2.2.1
  · exact left.2.2.2.1
  · exact left.2.2.2.2

theorem image_test_certificate (A B C D : ℝ) (h : ImageTest A B C D) :
    Certificate A B C D (middleRoot (A+D) (B+C)) := by
  rcases h with ⟨hA,hB,hC,hD,hc,hx,hz⟩
  have hr := root_spec (A+D) (B+C) (add_pos hA hD) hc
  exact ⟨hA,hB,hC,hD,hr.1,hr.2.1,hr.2.2,hx,hz⟩

theorem forward_image_test (g x y z : ℝ) (h : Stochastic g x y z) :
    ImageTest (ca g x y z) (cb g x y z) (cc g x y z) (cd g x y z) := by
  have hr := forward_root g x y z h
  have hp := positive_contrasts g x y z h
  have hm := mixed_bounds g x y z h
  rcases h with ⟨hg0,hg1,hx0,hx1,hy0,hy1,hz0,hz1⟩
  refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,?_,?_⟩
  · have hf := factorization g x y z 0
    have hprod := mul_pos hy0 (by linarith : 0 < 2+mixed g x z)
    unfold polynomial at hf
    nlinarith
  · dsimp
    rw [hr]
    constructor
    · have hprod : 0 < 4*g*x*(1-y)*(y+3) := by positivity
      unfold cc cd
      nlinarith
    · have hprod : 0 < 4*(1-g)*z*(1-y)*(y+3) := by positivity
      unfold ca cb
      nlinarith

/-- An exact semialgebraic-with-one-square-root membership test for the compressed model. -/
theorem image_iff (A B C D : ℝ) :
    ImageTest A B C D ↔ ∃ g x y z, Stochastic g x y z ∧
      ca g x y z = A ∧ cb g x y z = B ∧ cc g x y z = C ∧ cd g x y z = D := by
  constructor
  · intro h
    let y := middleRoot (A+D) (B+C)
    exact ⟨mass C D y,edge C D y,y,edge B A y,
      inverse_certificate A B C D y (image_test_certificate A B C D h)⟩
  · rintro ⟨g,x,y,z,h,rfl,rfl,rfl,rfl⟩
    exact forward_image_test g x y z h

/-- No two strictly stochastic parameter points give the same F matrix in this orientation. -/
theorem population_injective (g x y z g' x' y' z' : ℝ)
    (h : Stochastic g x y z) (h' : Stochastic g' x' y' z')
    (heq : population g x y z = population g' x' y' z') :
    g=g' ∧ x=x' ∧ y=y' ∧ z=z' := by
  have hc := congrArg contrasts heq
  rw [population_chart,population_chart,chart_contrasts,chart_contrasts] at hc
  have hA := congrFun hc 0
  have hB := congrFun hc 1
  have hC := congrFun hc 3
  have hD := congrFun hc 4
  dsimp at hA hB hC hD
  have r := recover_forward g x y z h
  have r' := recover_forward g' x' y' z' h'
  have hy : y=y' := by rw [← r.1,← r'.1,hA,hB,hC,hD]
  subst y'
  refine ⟨?_,?_,rfl,?_⟩
  · rw [← r.2.1,← r'.2.1,hC,hD]
  · rw [← r.2.2.1,← r'.2.2.1,hC,hD]
  · rw [← r.2.2.2,← r'.2.2.2,hA,hB]

end FiveCycle
