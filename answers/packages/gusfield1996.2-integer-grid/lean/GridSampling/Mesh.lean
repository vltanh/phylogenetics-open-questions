module
public import GridSampling.Corners
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Clearing corner denominators and rounding a strict interior point. -/
@[expose] public noncomputable section
namespace GridSampling
variable {rows : List Halfplane} {B : ℕ}

theorem cramer (normals : ∀ r ∈ rows, r.a.natAbs ≤ B ∧ r.b.natAbs ≤ B)
    {x y : ℝ} (h : Corner rows x y) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2*B^2 ∧ ∃ u v : ℤ, (q:ℝ)*x=u ∧ (q:ℝ)*y=v := by
  obtain ⟨_,r,hr,s,hs,hne,h1,h2⟩ := h
  have hq : (det r s).natAbs ≤ 2*B^2 := by
    unfold det
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,pow_two,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (normals r hr).1 (normals s hs).2)
      (Nat.mul_le_mul (normals r hr).2 (normals s hs).1)
  refine ⟨(det r s).natAbs,Int.natAbs_pos.mpr hne,hq,?_⟩
  let u := r.c*s.b-r.b*s.c
  let v := r.a*s.c-r.c*s.a
  have ux : (det r s:ℝ)*x=u := by
    unfold det u
    push_cast
    unfold term at h1 h2
    linear_combination (s.b:ℝ)*h1 - (r.b:ℝ)*h2
  have vy : (det r s:ℝ)*y=v := by
    unfold det v
    push_cast
    unfold term at h1 h2
    linear_combination (r.a:ℝ)*h2 - (s.a:ℝ)*h1
  rcases Int.natAbs_eq (det r s) with hp|hn
  · rw [hp,Int.cast_natCast] at ux vy
    exact ⟨u,v,ux,vy⟩
  rw [hn,Int.cast_neg,Int.cast_natCast,neg_mul] at ux vy
  exact ⟨-u,-v,by rw [Int.cast_neg]; linarith,by rw [Int.cast_neg]; linarith⟩

theorem rational_point (normals : ∀ r ∈ rows, r.a.natAbs ≤ B ∧ r.b.natAbs ≤ B)
    (hb : bounded rows) (nonempty : ∃ x y, inside rows x y) :
    ∃ q : ℕ, 0<q ∧ q≤6*B^2 ∧ ∃ u v : ℤ, inside rows ((u:ℝ)/q) ((v:ℝ)/q) := by
  obtain ⟨x,y,u,v,w,z,a,b,c,g⟩ := spanning hb nonempty
  obtain ⟨i,hi,bi,m,n,hm,hn⟩ := cramer normals a
  obtain ⟨j,hj,bj,p,q,hp,hq⟩ := cramer normals b
  obtain ⟨k,hk,bk,l,d,hl,hd⟩ := cramer normals c
  refine ⟨i+j+k,by omega,by omega,m+p+l,n+q+d,?_⟩
  intro r hr
  have pos : (0:ℝ) < ((i+j+k:ℕ):ℝ) := by positivity
  rw [term,←mul_div_assoc,←mul_div_assoc,←add_div,div_lt_iff₀ pos]
  push_cast
  rw [←hm,←hp,←hl,←hn,←hq,←hd]
  have pi : 0 < (i:ℝ) := by positivity
  have pj : 0 < (j:ℝ) := by positivity
  have pk : 0 < (k:ℝ) := by positivity
  have s1 := mul_le_mul_of_nonneg_left (a.1 r hr) pi.le
  have s2 := mul_le_mul_of_nonneg_left (b.1 r hr) pj.le
  have s3 := mul_le_mul_of_nonneg_left (c.1 r hr) pk.le
  unfold term at s1 s2 s3
  rcases g r hr with e|e|e
  · have := mul_lt_mul_of_pos_left e pi; unfold term at this; linarith
  · have := mul_lt_mul_of_pos_left e pj; unfold term at this; linarith
  have := mul_lt_mul_of_pos_left e pk; unfold term at this; linarith

theorem strict_grid (a b c x y h : ℤ) (hh : 0 < h) :
    (a:ℝ)*((x:ℝ)/h)+(b:ℝ)*((y:ℝ)/h)<c ↔ a*x+b*y ≤ h*c-1 := by
  have hr : (0:ℝ) < h := by exact_mod_cast hh
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_lt_iff₀ hr]
  have eq : ((a:ℝ)*x+b*y < c*h) ↔ a*x+b*y<c*h := by exact_mod_cast Iff.rfl
  rw [eq, mul_comm c h]
  omega

theorem rounded_slack (B h Q error : ℝ) (hB : 0 ≤ B) (hq : 0 < Q) (hh : B*Q<h)
    (herr : error ≤ B/h) : error < 1/Q := by
  have hpos : 0 < h := lt_of_le_of_lt (mul_nonneg hB hq.le) hh
  apply lt_of_le_of_lt herr
  rw [div_lt_div_iff₀ hpos hq]
  simpa using hh

theorem slack {u v : ℤ} {r : Halfplane} {q : ℕ} (hq : 0 < q)
    (h : term r ((u:ℝ)/q) ((v:ℝ)/q) < r.c) :
    term r ((u:ℝ)/q) ((v:ℝ)/q) + 1/q ≤ r.c := by
  have hp : 0 < (q:ℝ) := by positivity
  have e := (strict_grid r.a r.b r.c u v q (by omega)).mp (by simpa [term] using h)
  have t : (r.a:ℝ)*u+r.b*v ≤ (q:ℝ)*r.c-1 := by exact_mod_cast e
  rw [term,←mul_div_assoc,←mul_div_assoc,←add_div,←add_div,div_le_iff₀ hp]
  linarith

theorem near_round (x : ℝ) (a : ℤ) (ha : a.natAbs ≤ B) {h : ℝ} (hh : 0<h) :
    (a:ℝ)*(round (x*h)/h) ≤ a*x + (B:ℝ)/2/h := by
  have b : |(a:ℝ)| ≤ B := by
    have t : ((a.natAbs:ℕ):ℝ) ≤ B := by exact_mod_cast ha
    simpa only [Nat.cast_natAbs,Int.cast_abs] using t
  have e := mul_le_mul b (abs_sub_round (x*h)) (abs_nonneg _) (by positivity)
  rw [←abs_mul,abs_le] at e
  rw [←mul_div_assoc,div_le_iff₀ hh,add_mul,div_mul_cancel₀ _ hh.ne']
  linarith

theorem universal_mesh (rows : List Halfplane) (B : ℕ) (hB : 1≤B)
    (normals : ∀ r ∈ rows, r.a.natAbs ≤ B ∧ r.b.natAbs ≤ B)
    (hb : bounded rows) (nonempty : ∃ x y, inside rows x y) :
    (∃ q : ℕ, 0<q ∧ q≤6*B^2 ∧ ∃ u v : ℤ, inside rows ((u:ℝ)/q) ((v:ℝ)/q)) ∧
    (∀ h : ℕ, 6*B^3<h → ∃ u v : ℤ, inside rows ((u:ℝ)/h) ((v:ℝ)/h)) := by
  obtain ⟨q,hq,bq,u,v,h⟩ := rational_point normals hb nonempty
  refine ⟨⟨q,hq,bq,u,v,h⟩,?_⟩
  intro d hd
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  let x := (u:ℝ)/q
  let y := (v:ℝ)/q
  refine ⟨round (x*d),round (y*d),?_⟩
  intro r hr
  have ha := near_round x r.a (normals r hr).1 hp
  have hb' := near_round y r.b (normals r hr).2 hp
  have hq' : 0 < (q:ℝ) := by positivity
  have bd : (B:ℝ)*q < d := by
    have t : B*q < d := calc
      _ ≤ B*(6*B^2) := Nat.mul_le_mul_left _ bq
      _ = 6*B^3 := by ring
      _ < _ := hd
    exact_mod_cast t
  have hrnd := rounded_slack B d q ((B:ℝ)/d) (by positivity) hq' bd le_rfl
  have hs : term r x y + 1/q ≤ r.c := slack hq (h r hr)
  unfold term at hs ⊢
  rw [show (B:ℝ)/2/d = (B:ℝ)/d/2 by ring] at ha hb'
  linarith
end GridSampling
