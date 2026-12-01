module
public import WatermanScan.Scores
@[expose] public noncomputable section
namespace WatermanScan

theorem exceptional_difference (m i h j : ℕ) (hm : 0 < m) (lo : 10*m ≤ i)
    (hi : i ≤ 11*m) (small : h < 2*m) (past : 2*m < j) :
    curve m i h j-curve m i (2*m) j =
      2*(2*(m:ℤ)-h)*((turn m i:ℤ)+h+2*m-j)+shock m := by
  rw [curve_formula m i h j hm lo hi (by omega) (by omega),
    curve_formula m i (2*m) j hm lo hi (by omega) past]
  have ne : h ≠ 2*m := by omega
  simp only [if_neg ne,if_pos rfl,ite_true,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem exceptional_bounds (m i h j : ℕ) (hm : 0 < m) (lo : 10*m ≤ i)
    (hi : i ≤ 11*m) (small : h < 2*m) (past : 2*m < j) (endj : j ≤ 9*m) :
    0 < curve m i h j-curve m i (2*m) j ∧
    curve m i h j-curve m i (2*m) j ≤ 64*(m:ℤ)^2 := by
  rw [exceptional_difference m i h j hm lo hi small past]
  have mz : (0:ℤ) < m := by exact_mod_cast hm
  have hz : (0:ℤ) ≤ h := by positivity
  have hzmax : (h:ℤ) < 2*m := by exact_mod_cast small
  have tlo : (3:ℤ)*m ≤ turn m i := by exact_mod_cast (show 3*m ≤ turn m i by dsimp [turn]; omega)
  have thi : (turn m i:ℤ) ≤ 4*m := by exact_mod_cast (show turn m i ≤ 4*m by dsimp [turn]; omega)
  have jlo : 2*(m:ℤ) < j := by exact_mod_cast past
  have jhi : (j:ℤ) ≤ 9*m := by exact_mod_cast endj
  have xlo : 0 ≤ 2*(m:ℤ)-h := by omega
  have blo : -4*(m:ℤ) ≤ (turn m i:ℤ)+h+2*m-j := by omega
  have bhi : (turn m i:ℤ)+h+2*m-j ≤ 8*m := by omega
  have prodlo := mul_nonneg xlo (show 0 ≤ (turn m i:ℤ)+h+2*m-j+4*m by omega)
  have prodhi := mul_nonneg xlo (show 0 ≤ 8*(m:ℤ)-((turn m i:ℤ)+h+2*m-j) by omega)
  have mh := mul_nonneg hz mz.le
  have square := sq_pos_of_pos mz
  dsimp [shock]
  constructor <;> nlinarith

theorem candidate_curve (m i j h : ℕ) (hm : 0 < m) (lo : 10*m ≤ i) (hi : i ≤ 11*m)
    (small : h ≤ 2*m) :
    «prefix» m h+gap m (i-h)+gap m (j-h) = curve m i h j := by
  rw [curve,(prefix_paths m i hm lo hi).1 h small]

theorem optimum_late (m i j : ℕ) (hm : 0 < m) (lo : 10*m ≤ i) (hi : i ≤ 11*m)
    (past : 2*m < j) (endj : j ≤ 9*m) : optimum m i j = curve m i (2*m) j := by
  have least := (prefix_paths m i hm lo hi).2 j past endj
  apply le_antisymm
  · apply least.2
    exact ⟨2*m,le_refl _,(candidate_curve m i j (2*m) hm lo hi (le_refl _)).symm⟩
  · obtain ⟨h,hh,eq⟩ := least.1
    rw [eq,candidate_curve m i j h hm lo hi hh]
    by_cases same : h = 2*m
    · simp [same]
    · have bound := (exceptional_bounds m i h j hm lo hi (by omega) past endj).1
      omega

theorem later_fresh_premium (m i j : ℕ) (hm : 0 < m) (lo : 10*m ≤ i) (hi : i ≤ 11*m)
    (past : 2*m+1 < j) (endj : j ≤ 9*m) :
    curve m i (j-1) j-curve m i (2*m) j = opener m+2*(j-1-2*m) := by
  have prev := optimum_late m i (j-1) hm lo hi (by omega) (by omega)
  have dpos : 0 < j-1-2*m := by omega
  have dnext : j-2*m = (j-1-2*m)+1 := by omega
  have one : j-(j-1) = 1 := by omega
  unfold curve at prev ⊢
  rw [prev,one,dnext]
  have nz : j-1-2*m ≠ 0 := by omega
  have drel : ((j-1-2*m:ℕ):ℤ)+1+2*m = j := by exact_mod_cast (show j-1-2*m+1+2*m=j by omega)
  simp [gap,nz,Nat.cast_add]
  nlinarith [drel]

theorem later_fresh_above (m i j h : ℕ) (hm : 0 < m) (lo : 10*m ≤ i) (hi : i ≤ 11*m)
    (small : h ≤ 2*m) (past : 2*m+1 < j) (endj : j ≤ 9*m) :
    curve m i h j < curve m i (j-1) j := by
  have premium := later_fresh_premium m i j hm lo hi past endj
  have square : 0 < (m:ℤ)^2 := sq_pos_of_pos (by exact_mod_cast hm)
  have dp : (0:ℤ) ≤ (j-1-2*m:ℕ) := by positivity
  by_cases eq : h = 2*m
  · rw [eq]
    dsimp [opener] at premium
    omega
  · have bound := (exceptional_bounds m i h j hm lo hi (by omega) (by omega) endj).2
    dsimp [opener] at premium
    omega

theorem last_never_crosses (m i t : ℕ) (hm : 0 < m) (lo : 10*m ≤ i)
    (hi : i ≤ 11*m) (past : 2*m < t) (endt : t ≤ 16*m) :
    curve m i (2*m) t < curve m i (2*m-1) t := by
  have eq := exceptional_difference m i (2*m-1) t hm lo hi (by omega) past
  have castrel : ((2*m-1:ℕ):ℤ)+1 = 2*m := by exact_mod_cast (show 2*m-1+1=2*m by omega)
  have cast : ((2*m-1:ℕ):ℤ) = 2*m-1 := by omega
  have tl : (3:ℤ)*m ≤ turn m i := by exact_mod_cast (show 3*m ≤ turn m i by dsimp [turn]; omega)
  have th : (t:ℤ) ≤ 16*m := by exact_mod_cast endt
  have mz : (1:ℤ) ≤ m := by exact_mod_cast hm
  have sq : (m:ℤ) ≤ (m:ℤ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr mz) (show 0 ≤ (m:ℤ) by positivity)]
  rw [cast] at eq
  dsimp [shock] at eq
  nlinarith

end WatermanScan
