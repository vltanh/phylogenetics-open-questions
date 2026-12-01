module
public import BellmanMesh
public import BellmanCheck
@[expose] public section
noncomputable section
namespace FiveLeaf.Bellman

theorem fine_cast {d v z w h u a b : ℤ} (p : fine d v z w h u a b) :
    fine (d:ℝ) (v:ℝ) (z:ℝ) (w:ℝ) (h:ℝ) (u:ℝ) (a:ℝ) (b:ℝ) := by
  dsimp only [fine] at *
  obtain ⟨p0,p1,p2,p3,p4⟩ := p
  exact ⟨by exact_mod_cast p0,by exact_mod_cast p1,by exact_mod_cast p2,by exact_mod_cast p3,by exact_mod_cast p4⟩

/-- A polynomial whose Bernstein coefficients are nonnegative is nonnegative
on the unit interval. Positive scalings of coefficients leave their signs unchanged. -/
theorem bernstein4 {c0 c1 c2 c3 c4 t : ℝ} (p0 : 0≤c0) (p1 : 0≤4*c0+c1)
    (p2 : 0≤6*c0+3*c1+c2) (p3 : 0≤4*c0+3*c1+2*c2+c3)
    (p4 : 0≤c0+c1+c2+c3+c4) (lo : 0≤t) (hi : t≤1) :
    0≤c0+c1*t+c2*t^2+c3*t^3+c4*t^4 := by
  have ht : 0≤1-t := sub_nonneg.mpr hi
  have id : c0+c1*t+c2*t^2+c3*t^3+c4*t^4 =
      c0*(1-t)^4+(4*c0+c1)*t*(1-t)^3+(6*c0+3*c1+c2)*t^2*(1-t)^2+
      (4*c0+3*c1+2*c2+c3)*t^3*(1-t)+(c0+c1+c2+c3+c4)*t^4 := by ring
  rw [id]; positivity

theorem fine_sound {d v z w h u a b : ℝ} (dp : 0<d) (vp : 0<v) (chk : fine d v z w h u a b)
    (t : ℝ) (lo : 0≤t) (hi : t≤1) :
    reward (z/d) (lerp (w/d) ((w+h)/d) t)+lerp (a/v) (b/v) t ≤ u/v := by
  obtain ⟨c0,c1,c2,c3,c4⟩ := chk
  have bp := bernstein4 c0 c1 c2 c3 c4 lo hi
  let H := 6*d+2*w-z
  let P := (z-w)*(6*d+w)
  let Q := z-6*d-2*w
  change 0 ≤ (u-a)*d^5-v*z*P*H^2 + ((a-b)*d^5-v*z*h*(Q*H^2+4*P*H))*t+
      (-v*z*h^2*(-H^2+4*Q*H+4*P))*t^2+(-v*z*h^3*(-4*H+4*Q))*t^3+
      (4*v*z*h^4)*t^4 at bp
  apply (mul_le_mul_iff_of_pos_right (show 0<d^5*v by positivity)).mp
  unfold reward lerp
  field_simp [dp.ne',vp.ne']
  unfold H P Q at bp
  nlinarith only [bp]

def posAt (q : Data) (i : ℕ) := ((q.get i).pos:ℝ)/q.d
def valAt (q : Data) (i : ℕ) := ((q.get i).ordinate:ℝ)/q.v

theorem checked_mesh (q : Data) (n : ℕ) (np : 0<n) (dpos : 0<q.d) (vpos : 0<q.v)
    (beg : (q.get 0).pos=0) (endpt : (q.get n).pos=q.d)
    (inc : ∀i<n,(q.get i).pos<(q.get (i+1)).pos) (checks : ∀i≤n,row q i=true) :
    Mesh (posAt q) (valAt q) n := by
  have dp : 0<(q.d:ℝ) := by exact_mod_cast dpos
  have vp : 0<(q.v:ℝ) := by exact_mod_cast vpos
  refine ⟨np,by simp [posAt,beg],by simp [posAt,endpt,dp.ne'],?_,?_,?_⟩
  · intro i si
    unfold posAt
    apply div_lt_div_of_pos_right _ dp
    exact_mod_cast inc i si
  · intro i si
    have checked := checks i si
    simp only [row,Bool.and_eq_true,decide_eq_true_eq] at checked
    have good : (q.v:ℝ)*(q.get i).pos*(6*q.d+(q.get i).pos)^4 ≤
        16*(q.get i).ordinate*(q.d:ℝ)^5 := by exact_mod_cast checked.1
    unfold exitReward posAt valAt
    apply (mul_le_mul_iff_of_pos_right (show 0<16*(q.d:ℝ)^5*q.v by positivity)).mp
    field_simp [dp.ne',vp.ne']
    nlinarith only [good]
  · intro i si j sj t lo hi
    have checked := checks i si
    simp only [row,Bool.and_eq_true] at checked
    have cf := of_decide_eq_true (List.all_eq_true.mp checked.2 j (List.mem_range.mpr sj))
    have bound := fine_sound dp vp (fine_cast cf) t lo hi
    simp only [Int.cast_sub,add_sub_cancel] at bound
    simpa only [posAt,valAt,add_sub_cancel_left] using bound

theorem checked_bound (q : Data) (n : ℕ) (c : Mesh (posAt q) (valAt q) n) :
    FiveLeaf.inducibility≤1/7+(10/16807)*valAt q n := by
  simpa only [envelope_one] using super_bounds_inducibility (mesh_super c)

end FiveLeaf.Bellman
