module
public import BellmanUpper
@[expose] public section
noncomputable section
namespace FiveLeaf.Bellman

def marginal (z w : ℝ) := z*(6+w)*(6+2*w-z)^2

theorem reward_marginal (z w : ℝ) : reward z w=(z-w)*marginal z w := by unfold reward marginal;ring

set_option maxHeartbeats 1500000 in
theorem marginal_pair {x y a b : ℝ} (xp : 0≤x) (yp : 0≤y) (xa : x≤a) (yb : y≤b)
    (au : a≤1) (bu : b≤1) : marginal x y≤marginal a b ∧
    marginal a b-marginal x y≤448*(a-x)+288*(b-y) := by
  have ap : 0≤a := xp.trans xa
  have bp : 0≤b := yp.trans yb
  let term := fun x y : ℝ => 6+2*y-x
  have tl (u v : ℝ) (u0 : 0≤u) (u1 : u≤1) (v0 : 0≤v) (v1 : v≤1) :
      0≤term u v ∧ term u v≤8 := by unfold term; constructor <;> linarith
  have scale (u v : ℝ) (hu : 0≤u) (hv : u≤v) : u^2≤v^2 := sq_le_sq' (by linarith) hv
  obtain ⟨p0,p1⟩ := tl x y xp (xa.trans au) yp (yb.trans bu)
  obtain ⟨q0,q1⟩ := tl a y ap au yp (yb.trans bu)
  obtain ⟨r0,r1⟩ := tl a b ap au bp bu
  have sq4 := scale _ _ r0 r1
  have diff1 : marginal a y-marginal x y =
      (a-x)*(6+y)*((term a y)^2-x*(term a y+term x y)) := by unfold marginal term;ring
  have diff2 : marginal a b-marginal a y =
      (b-y)*(a*(term a b)^2+2*a*(6+y)*(term a b+term a y)) := by unfold marginal term;ring
  have pos1 : 0≤(term a y)^2-x*(term a y+term x y) := by
    have s0 : 5≤term a y := by unfold term;linarith
    have s1 : (25:ℝ)≤(term a y)^2 := by simpa only [show (5:ℝ)^2=25 by norm_num] using sq_le_sq' (by linarith : -(term a y)≤5) s0
    have u := mul_le_mul xa (show term a y+term x y≤16 by linarith) (by linarith) ap
    nlinarith only [s1,u,au]
  have pos2 : 0≤a*(term a b)^2+2*a*(6+y)*(term a b+term a y) := by positivity
  have mono1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr xa) (by linarith : 0≤6+y)) pos1
  have mono2 := mul_nonneg (sub_nonneg.mpr yb) pos2
  have leftBound : (6+y)*((term a y)^2-x*(term a y+term x y))≤448 := by
    have neg := mul_nonneg xp (add_nonneg q0 p0)
    exact (mul_le_mul (show 6+y≤7 by linarith) (show (term a y)^2-x*(term a y+term x y)≤64 by nlinarith only [scale _ _ q0 q1,neg]) pos1 (by norm_num)).trans (by norm_num)
  have rightBound : a*(term a b)^2+2*a*(6+y)*(term a b+term a y)≤288 := by
    have p := mul_le_mul au sq4 (sq_nonneg _) (by norm_num : (0:ℝ)≤1)
    have q := mul_le_mul (show 2*a*(6+y)≤14 by nlinarith only [mul_nonneg (sub_nonneg.mpr au) (show 0≤6+y by linarith),yb,bu])
      (show term a b+term a y≤16 by linarith) (add_nonneg r0 q0) (by norm_num : (0:ℝ)≤14)
    nlinarith only [p,q]
  constructor
  · linarith
  · have b1 := mul_le_mul_of_nonneg_left leftBound (sub_nonneg.mpr xa)
    have b2 := mul_le_mul_of_nonneg_left rightBound (sub_nonneg.mpr yb)
    nlinarith only [diff1,diff2,b1,b2]

theorem exit_lipschitz {a b : ℝ} (ap : 0≤a) (ab : a≤b) (bu : b≤1) :
    exitReward b-exitReward a≤236*(b-a) := by
  let x := 6+a
  let y := 6+b
  have xp : 0≤x := by dsimp [x];linarith
  have yp : 0≤y := by dsimp [y];linarith
  have xu : x≤7 := by dsimp [x];linarith
  have yu : y≤7 := by dsimp [y];linarith
  have powers (k : ℕ) : x^k≤7^k ∧ y^k≤7^k := ⟨pow_le_pow_left₀ xp xu _,pow_le_pow_left₀ yp yu _⟩
  have m21 := mul_le_mul (powers 2).1 yu yp (by norm_num)
  have m12 := mul_le_mul xu (powers 2).2 (sq_nonneg _) (by norm_num)
  have inner : y^3+y^2*x+y*x^2+x^3≤1372 := by nlinarith only [(powers 3).1,(powers 3).2,m21,m12]
  have coeff : y^4 + a*(y^3+y^2*x+y*x^2+x^3) ≤ 3776 := by
    have h := mul_le_mul (ab.trans bu) inner (show 0≤y^3+y^2*x+y*x^2+x^3 by positivity) (by norm_num : (0:ℝ)≤1)
    nlinarith only [(powers 4).2,h]
  have key : 16*(exitReward b-exitReward a)=(b-a)*(y^4+a*(y^3+y^2*x+y*x^2+x^3)) := by
    unfold exitReward x y;ring
  nlinarith only [key,mul_le_mul_of_nonneg_left coeff (sub_nonneg.mpr ab)]

def point (m i : ℕ) : ℝ := (i:ℝ)/m
def roundIndex (m : ℕ) (z : ℝ) := ⌊(m:ℝ)*z⌋₊

theorem rounding_bounds {m : ℕ} (mp : 0<m) {z : ℝ} (lo : 0≤z) (hi : z≤1) :
    roundIndex m z ≤ m ∧ 0 ≤ point m (roundIndex m z) ∧ point m (roundIndex m z) ≤ z ∧
    z-point m (roundIndex m z) ≤ 1/(m:ℝ) := by
  have p : (0:ℝ)<m := by exact_mod_cast mp
  have h := Nat.floor_le (mul_nonneg p.le lo)
  have b := Nat.lt_floor_add_one ((m:ℝ)*z)
  unfold roundIndex point
  refine ⟨Nat.floor_le_of_le (by nlinarith only [mul_le_mul_of_nonneg_left hi p.le]),by positivity,
    (div_le_iff₀ p).mpr (by linarith),?_⟩
  rw [sub_le_iff_le_add,←add_div,le_div_iff₀ p];linarith

/-- Any majorant of the discrete Bellman updates extends to a majorant of the
continuous recursion, with a uniform error independent of the number of splits. -/
theorem uniform_grid_upper (m : ℕ) (mp : 0<m) (L : ℕ → ℝ)
    (endpoints : ∀j≤m,exitReward (point m j)≤L j)
    (steps : ∀j≤m,∀i<j,reward (point m j) (point m i)+L i≤L j) :
    FiveLeaf.inducibility ≤ 1/7+(10/16807)*(L m+972/(m:ℝ)) := by
  have pm : (0:ℝ)<m := by exact_mod_cast mp
  let R := fun z => roundIndex m z
  let P := fun z => point m (R z)
  let F := fun z => L (R z)+(z-P z)*marginal z z+(736/(m:ℝ))*P z+236/(m:ℝ)
  have supF : Super F := by
    constructor
    · intro z lo hi
      obtain ⟨bound,pl,pu,delta⟩ := rounding_bounds mp lo hi
      have ex := exit_lipschitz pl pu hi
      have en := endpoints _ bound
      have pos : 0≤marginal z z := by unfold marginal;positivity
      have a := mul_nonneg (sub_nonneg.mpr pu) pos
      have b := mul_nonneg (show 0≤736/(m:ℝ) by positivity) pl
      have c := mul_le_mul_of_nonneg_left delta (by norm_num : (0:ℝ)≤236)
      unfold F P R
      simp only [div_eq_mul_inv,one_mul] at ex en a b c ⊢
      linarith only [ex,en,a,b,c]
    · intro z w wl wz zu
      have zl := wl.trans wz
      have wu := wz.trans zu
      obtain ⟨bz,pz,az,ez⟩ := rounding_bounds mp zl zu
      obtain ⟨bw,pw,aw,ew⟩ := rounding_bounds mp wl wu
      have cmp : R w≤R z := Nat.floor_mono (mul_le_mul_of_nonneg_left wz pm.le)
      have pp : P w≤P z := div_le_div_of_nonneg_right (by exact_mod_cast cmp) pm.le
      have step : reward (P z) (P w)+L (R w)≤L (R z) := by
        rcases lt_or_eq_of_le cmp with h|h
        · exact steps _ bz _ h
        · simp [P,h,reward]
      have lower := (marginal_pair wl wl wz le_rfl zu wu).1
      have upper := (marginal_pair zl wl le_rfl wz zu zu).1
      have close := (marginal_pair pz pw az aw zu wu).2
      have approx : marginal z w-marginal (P z) (P w) ≤ 736/(m:ℝ) := by
        unfold P R
        simp only [div_eq_mul_inv,one_mul] at close ez ew ⊢
        linarith only [close,ez,ew]
      have c1 := mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr aw)
      have c2 := mul_le_mul_of_nonneg_left upper (sub_nonneg.mpr az)
      have c3 := mul_le_mul_of_nonneg_left approx (sub_nonneg.mpr pp)
      change (w-P w)*marginal w w≤(w-P w)*marginal z w at c1
      change (z-P z)*marginal z w≤(z-P z)*marginal z z at c2
      rw [reward_marginal] at step ⊢
      unfold F;nlinarith only [step,c1,c2,c3]
  have one : R 1=m := by simp [R,roundIndex]
  have pe : P 1=1 := by simp [P,one,point,pm.ne']
  apply le_trans (super_bounds_inducibility supF) (le_of_eq ?_)
  unfold F;rw [pe,one];ring

end FiveLeaf.Bellman
