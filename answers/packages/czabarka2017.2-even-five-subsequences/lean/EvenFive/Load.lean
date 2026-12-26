import EvenFive.Averages

/-! The relative first difference at the host root is a weighted average of contributions from crossing and internal copies. -/
namespace EvenFive

theorem load_eq {k x : ℕ} (hk : 1 ≤ k) (hx : k ≤ x) :
    load k x * f k x = x * (f k x - f k (x-1)) := by
  rw [load,ite_eq_left hx]
  have h := f_pos hk hx
  field_simp

theorem load_diag {k : ℕ} (hk : 1 ≤ k) : load k k = k := by
  rw [load,ite_eq_left le_rfl, f_small (show k-1<k by omega)]
  simp

theorem load_bound {K k : ℕ} (S : Through K) (hk : 1 ≤ k) (hu : k ≤ K) (x : ℕ) :
    0 ≤ load k x ∧ load k x ≤ k := by
  by_cases hx : k ≤ x
  · have e := load_eq hk hx
    have d := deletion_bound S x k hk hu
    unfold DeleteBound at d
    have m := (S k hk hu).mono hk (show x-1 ≤ x by omega)
    constructor
    · apply nonneg_of_mul_nonneg_left _ (f_pos hk hx)
      rw [e]
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr m)
    · apply le_of_mul_le_mul_right _ (f_pos hk hx)
      linarith only [d,e]
  simp [load,hx]

theorem load_one {n : ℕ} (hn : 1 ≤ n) : load 1 n=1 := by
  apply mul_right_cancel₀ (f_pos (by decide : 1≤1) hn).ne'
  rw [load_eq (by decide) hn, f_one, f_one, Nat.cast_sub hn,Nat.cast_one]; ring

theorem load_two {n : ℕ} (hn : 2 ≤ n) : load 2 n=2 := by
  apply mul_right_cancel₀ (f_pos (by decide : 1≤2) hn).ne'
  rw [load_eq (by decide) hn, f_two, f_two]
  simp only [c2,Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
  ring

theorem load_three {n : ℕ} (hn : 3 ≤ n) : load 3 n=3 := by
  apply mul_right_cancel₀ (f_pos (by decide : 1≤3) hn).ne'
  rw [load_eq (by decide) hn, f_three, f_three]
  simp only [c3,Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
  ring

def scale (x y : ℕ) : ℚ := ((x:ℚ)+y)/x

def share (k x y : ℕ) : ℚ := f k x / f k (x+y)

def mass (k x y : ℕ) : ℚ := (f k x + f k y) / f k (x+y)

def meanStep (p q x : ℚ) : ℚ := p + (q-p)*(x-p)/(2*x-p-q)

def center (k x y : ℕ) : ℚ :=
  if k%2=0 then load (k/2) x
  else if x=y then (load (k/2) x+load ((k+1)/2) x)/2
  else meanStep (load (k/2) x) (load ((k+1)/2) x) x

theorem center_even (i x y : ℕ) : center (2*i) x y = load i x := by simp [center]

theorem center_odd (i x y : ℕ) : center (2*i+1) x y =
    if x=y then (load i x+load (i+1) x)/2 else meanStep (load i x) (load (i+1) x) x := by
  simp [center,show (2*i+1)/2=i by omega,show (2*i+1+1)/2=i+1 by omega]

theorem scale_even {x : ℕ} (hx : 1 ≤ x) : scale x x = 2 := by
  unfold scale
  have xp : (0:ℚ) < x := by positivity
  field_simp
  ring

theorem scale_odd {x y : ℕ} (he : x=y+1) : scale x y = 2-1/(x:ℚ) := by
  subst x
  unfold scale
  push_cast
  have hp : (0:ℚ) < y+1 := by positivity
  field_simp
  ring

theorem scale_range {x y : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) :
    0 ≤ scale x y ∧ scale x y ≤ 2 := by
  unfold scale
  have hp : (0:ℚ) < x := by positivity
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith only [Nat.cast_le (α:=ℚ) |>.mpr hy])⟩

private theorem center_product {u v u' v' p q x : ℚ} (hx : 0 < x) (hd : 0 < 2*x-p-q)
    (a : p*u=x*(u-u')) (b : q*v=x*(v-v')) :
    meanStep p q x * (u*v'+v*u') = x*((u*v'+v*u')-(u'*v'+v'*u')) := by
  have e : u'=u-p*u/x := by field_simp; linarith only [a]
  have g : v'=v-q*v/x := by field_simp; linarith only [b]
  unfold meanStep
  rw [add_mul,div_mul_eq_mul_div,add_comm,← eq_sub_iff_add_eq,div_eq_iff hd.ne', e, g]
  field_simp
  ring

theorem center_eq {K k x y : ℕ} (S : Through K) (hk : 2 ≤ k) (hu : k ≤ K)
    (hn : k ≤ x+y) (hy : y ≤ x) (hx : x ≤ y+1) :
    center k x y * h k x y = x * (h k x y - h k (x-1) y) := by
  obtain ⟨i,e⟩ : ∃ i, k=2*i ∨ k=2*i+1 := ⟨k/2,by omega⟩
  rcases e with rfl|rfl
  · rw [center_even, h_even, h_even]
    linarith only [congrArg (· * f i y) (load_eq (show 1≤ i by omega) (show i≤x by omega))]
  rw [center_odd,h_odd,h_odd]
  have a := load_eq (show 1≤ i by omega) (show i≤x by omega)
  have b := load_eq (show 1≤ i+1 by omega) (show i+1≤x by omega)
  split
  · next he =>
      subst y
      linarith only [congrArg (· * f (i+1) x) a,congrArg (· * f i x) b]
  · next he =>
      rw [show y=x-1 by omega]
      have hp := (load_bound S (show 1≤ i by omega) (by omega) x).2
      have hq := (load_bound S (show 1≤ i+1 by omega) (by omega) x).2
      have en : (2:ℚ)*x > i+((i+1:ℕ):ℚ) := by exact_mod_cast (show 2*x>i+(i+1) by omega)
      refine center_product (by exact_mod_cast (show 0<x by omega)) ?_ a b
      linarith

theorem load_rec {K k x y : ℕ} (S : Through K) (hk : 2 ≤ k) (hu : k ≤ K)
    (hn : k ≤ x+y) (hy : y ≤ x) (hx : x ≤ y+1) :
    load k (x+y) = scale x y * (center k x y +
      share k x y * load k x - mass k x y * center k x y) := by
  have a := load_eq (show 1 ≤ k by omega) hn
  have b : load k x * f k x = x * (f k x - f k (x-1)) := by
    by_cases he : k ≤ x
    · exact load_eq (by omega) he
    · rw [f_small (show x<k by omega),f_small (show x-1<k by omega)]; ring
  have c := center_eq S hk hu hn hy hx
  have d := f_split hk x y hx (by omega)
  have e := f_split hk (x-1) y (by omega) (by omega)
  rw [show x-1+y=x+y-1 by omega] at e
  rw [Nat.cast_add] at a
  have hp := f_pos (show 1 ≤ k by omega) hn
  have xp : (0:ℚ) < x := by exact_mod_cast (show 0<x by omega)
  unfold scale share mass
  field_simp
  linear_combination (x:ℚ)*a - ((x:ℚ)+y)*b - ((x:ℚ)+y)*c +
    ((x:ℚ)+y)*(x-center k x y)*d - ((x:ℚ)+y)*x*e

theorem mass_bounds {K k x y : ℕ} (S : Through K) (hk : 2 ≤ k) (hu : k ≤ K)
    (hn : k ≤ x+y) (hy : y ≤ x) (hx : x ≤ y+1) :
    0 ≤ share k x y ∧ share k x y ≤ mass k x y ∧
    mass k x y ≤ 2 * share k x y ∧ mass k x y ≤ 2 / 2^k ∧ mass k x y ≤ 1 := by
  have hp := f_pos (show 1 ≤ k by omega) hn
  have hf := f_nn (show 1 ≤ k by omega)
  have hs := S k (by omega) hu
  have hd := doubling S x y k hy hx (by omega) hu
  unfold Twice at hd
  unfold share mass
  refine ⟨div_nonneg (hf x) hp.le,
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (hf y)) hp.le,?_,
    (div_le_div_iff₀ hp (by positivity)).mpr (by linarith only [hd]),?_⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hs.mono (by omega) hy]) hp.le
  · rw [div_le_iff₀ hp, one_mul]
    exact (le_add_of_nonneg_right (h_nn hk x y)).trans (hs.bound hk x y)

theorem response_lower {K k x y : ℕ} (S : Through K) (hk : 2 ≤ k) (hu : k ≤ K)
    (hn : k ≤ x+y) (hy : y ≤ x) (hx : x ≤ y+1)
    (b l : ℚ) (cb : b ≤ center k x y) (hl : l ≤ load k x) (lp : 0 ≤ l) (lb : l ≤ 2*b) :
    scale x y * (b - 2 / 2^k * (b-l/2)) ≤ load k (x+y) := by
  obtain ⟨ha,_,hw,hp,hw1⟩ := mass_bounds S hk hu hn hy hx
  rw [load_rec S hk hu hn hy hx]
  apply mul_le_mul_of_nonneg_left _ (scale_range (by omega) hy).1
  linarith only [mul_le_mul_of_nonneg_left hl ha, mul_le_mul_of_nonneg_right hw lp,
    mul_le_mul_of_nonneg_right hp (show 0 ≤ b-l/2 by linarith only [lb]),
    mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr cb)]

theorem scale_min {x y z : ℕ} (hx : x ≤ y+1) (hy : y ≤ x) (hz : 1 ≤ z) (hz' : z ≤ x) :
    2-1/(z:ℚ) ≤ scale x y := by
  rcases (show x=y ∨ x=y+1 by omega) with he|he
  · subst y; rw [scale_even (by omega)]; exact sub_le_self _ (by positivity)
  · rw [scale_odd he]
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hz')) _

end EvenFive
