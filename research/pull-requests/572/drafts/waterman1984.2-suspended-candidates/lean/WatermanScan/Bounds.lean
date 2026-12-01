module
public import WatermanScan.Defs
public noncomputable section
namespace WatermanScan
open scoped BigOperators

theorem gap_increments (m d : ℕ) (hm : 0 < m) (hd : 1 ≤ d) (hn : d+1 < 16*m) :
    0 < gap m (d+2) - gap m (d+1) ∧
    gap m (d+2) - gap m (d+1) < gap m (d+1) - gap m d := by
  have d0 : d ≠ 0 := by omega
  have size : (d:ℤ)+2 ≤ 16*m := by exact_mod_cast (show d+2 ≤ 16*m by omega)
  have scale : (1:ℤ) ≤ m := by exact_mod_cast hm
  simp [gap, slope, d0, Nat.cast_add, Nat.cast_ofNat]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr scale) (show 0 ≤ (m:ℤ) by positivity)]

theorem fixed_substitutions (m : ℕ) (hm : 0<m) :
    sub m 1=128*(m:ℤ)^2 ∧ sub m (2*m)=96*(m:ℤ)^2 ∧
    sub m (2*m+1)=8192*(m:ℤ)^2 := by
  have small : 1 < 2*m := by omega
  simp [sub, small]

theorem prefix_paths (m i : ℕ) (hm : 0<m) (lo : 10*m≤i) (hi : i≤11*m) :
    (∀ h, h≤2*m → optimum m i h=prefix m h+gap m (i-h)) ∧
    (∀ j, 2*m<j → j≤9*m →
      IsLeast {c : ℤ | ∃ h : ℕ, h≤2*m ∧ c=prefix m h+gap m (i-h)+gap m (j-h)}
        (optimum m i j)) := by
  -- Pending: count gap runs in Reach after the pathwise potential subtraction.
  sorry

theorem curve_expansion (m i h j : ℕ) (hm : 0<m) (lo : 10*m≤i) (hi : i≤11*m)
    (small : h≤2*m) (past : h<j) :
    curve m i h j=common m i j+2*(h:ℤ)*((j:ℤ)-(14*m-i))-2*(h:ℤ)^2-
      (if h=2*m then shock m else 0) := by
  have ltI : h<i := by omega
  have nz1 : i-h ≠ 0 := by omega
  have nz2 : j-h ≠ 0 := by omega
  rw [curve, (prefix_paths m i hm lo hi).1 h small]
  simp [prefix, gap, common, nz1, nz2, Nat.cast_sub ltI.le, Nat.cast_sub past.le]
  ring

theorem ordinary_difference (t h l j : ℤ) :
    (2*h*(j-t)-2*h^2)-(2*l*(j-t)-2*l^2)=2*(l-h)*(t+h+l-j) := by
  ring

theorem fresh_premium (m d : ℕ) (hd : 0<d) :
    gap m d + gap m 1 - gap m (d+1)=opener m+2*d := by
  have h : d ≠ 0 := by omega
  simp [gap, h, Nat.cast_add]
  ring

private theorem step_size (n j : ℕ) (score : ℕ → ℕ → ℤ) (strict eager : Bool) (pool : Saved) :
    (step n j score strict eager pool).saved.length ≤ pool.length+1 ∧
    (step n j score strict eager pool).probed.length ≤ pool.length := by
  constructor
  · dsimp only [step]
    split
    · simp only [List.length_cons]
      exact Nat.add_le_add_right (List.length_filterMap_le _ pool) 1
    · exact (List.length_filterMap_le _ pool).trans (Nat.le_succ _)
  · dsimp only [step]
    split
    · simp only [List.length_map, le_refl]
    · simpa only [List.length_map] using List.length_filter_le _ pool

theorem probe_ceiling (n j : ℕ) (score : ℕ → ℕ → ℤ) (strict eager : Bool) :
    (replay n score strict eager j).probed.length ≤ j-1 := by
  have inv : ∀ t, (replay n score strict eager t).saved.length ≤ t := by
    intro t
    induction t with
    | zero => exact Nat.le_refl 0
    | succ j ih =>
      exact (step_size n (j+1) score strict eager _).1.trans (Nat.add_le_add_right ih 1)
  cases j with
  | zero => exact Nat.le_refl 0
  | succ j => exact (step_size n (j+1) score strict eager _).2.trans (inv j)

theorem lazy_rectangle (m : ℕ) (hm : 0<m) (strict : Bool) :
    (m+1)^2*(2*m-1) ≤ rectangle m strict := by
  -- Pending: induct through admission, suspension, and wake events in step;
  -- show each h<2*m-1 is present in all (m+1)^2 lists of probes.
  sorry

theorem eager_rectangle (m : ℕ) (hm : 0<m) (strict : Bool) :
    (m+1)*(2*m)*(2*m-1)/2 ≤ early m strict := by
  -- Pending: before the exceptional origin each new winner rechecks every prior origin.
  sorry
end WatermanScan
