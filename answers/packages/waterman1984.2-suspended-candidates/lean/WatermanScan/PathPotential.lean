module
public import WatermanScan.Paths
public import WatermanScan.SubSums
@[expose] public noncomputable section
namespace WatermanScan

def PathSummary.runs {m i j : ℕ} {c : ℤ} (S : PathSummary m i j c) := S.vertical.length+S.horizontal.length

theorem transformed_cost {m i j : ℕ} {c : ℤ} (S : PathSummary m i j c) :
    c-slope m*((i:ℤ)+j) =
      ((S.positions.map (sub m)).sum-2*slope m*S.positions.length)+
      opener m*(S.runs:ℤ)-(squares S.vertical+squares S.horizontal) := by
  rcases S with ⟨V,H,P,Vpos,Hpos,left,right,cost,bounded,distinct,noH,oneH⟩
  dsimp only [PathSummary.runs]
  rw [cost,gap_sum m V Vpos,gap_sum m H Hpos,left,right]
  push_cast
  ring

theorem path_squares_bound {m i j : ℕ} {c : ℤ} (S : PathSummary m i j c)
    (hi : i ≤ 16*m) (hj : j ≤ 16*m) :
    squares S.vertical+squares S.horizontal ≤ 1024*(m:ℤ)^2 := by
  have square := squares_le_sum_square (S.vertical++S.horizontal)
  simp only [squares,List.map_append,List.sum_append,Nat.cast_add] at square
  have left := S.left
  have right := S.right
  have total : S.vertical.sum+S.horizontal.sum ≤ 32*m := by omega
  have totalZ : (S.vertical.sum:ℤ)+S.horizontal.sum ≤ 32*(m:ℤ) := by exact_mod_cast total
  have positive : 0 ≤ (S.vertical.sum:ℤ)+S.horizontal.sum := by positivity
  change squares S.vertical+squares S.horizontal ≤ _ at square
  nlinarith

theorem path_potential_lower {m i j : ℕ} {c : ℤ} (S : PathSummary m i j c)
    (hi : i ≤ 16*m) (hj : j ≤ 16*m) :
    opener m*(S.runs:ℤ)-1504*(m:ℤ)^2+
      (2*opener m-2*slope m)*laterCount m S.positions ≤ c-slope m*((i:ℤ)+j) := by
  have subBound := adjusted_sub_sum m S.positions S.distinct
  have squareBound := path_squares_bound S hi hj
  have right := S.right
  have len : S.positions.length ≤ 16*m := by omega
  have lenZ : (S.positions.length:ℤ) ≤ 16*(m:ℤ) := by exact_mod_cast len
  have mulBound := mul_le_mul_of_nonneg_left lenZ (show 0 ≤ 28*(m:ℤ) by positivity)
  rw [transformed_cost S]
  dsimp [shock] at subBound
  nlinarith

theorem path_has_vertical {m i j : ℕ} {c : ℤ} (S : PathSummary m i j c) (more : j < i) :
    1 ≤ S.vertical.length := by
  have left := S.left
  have right := S.right
  by_contra h
  have empty : S.vertical = [] := List.length_eq_zero_iff.mp (by omega)
  simp only [empty,List.sum_nil] at left
  omega

theorem later_premium_pos (m : ℕ) (hm : 0 < m) : 0 < 2*opener m-2*slope m := by
  have scale : (1:ℤ) ≤ m := by exact_mod_cast hm
  have square : (m:ℤ) ≤ (m:ℤ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr scale) (show 0 ≤ (m:ℤ) by positivity)]
  dsimp [opener,slope]
  nlinarith

theorem too_many_runs {m i j : ℕ} {c : ℤ} (S : PathSummary m i j c)
    (hm : 0 < m) (hi : i ≤ 16*m) (hj : j ≤ 16*m) (r : ℕ) (many : r+1 ≤ S.runs) :
    (r:ℤ)*opener m < c-slope m*((i:ℤ)+j) := by
  have lower := path_potential_lower S hi hj
  have nonneg : 0 ≤ (2*opener m-2*slope m)*(laterCount m S.positions:ℤ) :=
    mul_nonneg (later_premium_pos m hm).le (Nat.cast_nonneg _)
  have manyZ : (r:ℤ)+1 ≤ S.runs := by exact_mod_cast many
  have runsBound := mul_le_mul_of_nonneg_left manyZ (show 0 ≤ opener m by unfold opener; positivity)
  have scale : (1:ℤ) ≤ m := by exact_mod_cast hm
  have squarepos : 0 < (m:ℤ)^2 := sq_pos_of_pos (by exact_mod_cast hm)
  dsimp [opener] at lower runsBound nonneg ⊢
  nlinarith

theorem expensive_diagonal {m i j : ℕ} {c : ℤ} (S : PathSummary m i j c)
    (hm : 0 < m) (hi : i ≤ 16*m) (hj : j ≤ 16*m) (more : j < i)
    (expensive : 1 ≤ laterCount m S.positions) :
    2*opener m < c-slope m*((i:ℤ)+j) := by
  have lower := path_potential_lower S hi hj
  have runs : 1 ≤ S.runs := by
    have := path_has_vertical S more
    dsimp [PathSummary.runs]
    omega
  have runsZ : (1:ℤ) ≤ S.runs := by exact_mod_cast runs
  have runBound := mul_le_mul_of_nonneg_left runsZ (show 0 ≤ opener m by unfold opener; positivity)
  have lateZ : (1:ℤ) ≤ laterCount m S.positions := by exact_mod_cast expensive
  have lateBound := mul_le_mul_of_nonneg_left lateZ (later_premium_pos m hm).le
  have scale : (1:ℤ) ≤ m := by exact_mod_cast hm
  have square : (m:ℤ) ≤ (m:ℤ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr scale) (show 0 ≤ (m:ℤ) by positivity)]
  dsimp [opener,slope] at lower runBound lateBound ⊢
  nlinarith

end WatermanScan
