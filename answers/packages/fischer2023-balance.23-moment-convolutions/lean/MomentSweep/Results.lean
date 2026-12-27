module
public import MomentSweep.Recurrence
public import MomentSweep.PDA
public import MomentSweep.Triangle
import all MomentSweep.Defs
public section

namespace MomentSweep

theorem plane_count (N : ℕ) : total PlaneAt 0 N = cat N :=
  planeTotal_zero N

theorem transfer (r N : ℕ) : raw r N = (total PlaneAt r N : ℚ) / cat N :=
  pda_transfer r N

theorem moment_formula (r N : ℕ) (hr : 0 < r) :
    total PlaneAt r N = resolve (source r) N :=
  plane_moment r N hr

private theorem weighted_flip (p : ℕ) (U V : ℕ → ℕ) (k : ℕ) :
    weighted p U V k = weighted p V U k := by
  unfold weighted
  rw [← Finset.sum_range_reflect (fun i => Nat.dist i (k-i)^p * V i * U (k-i)) (k+1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ k := by simpa using Finset.mem_range.mp hi
  have hbase : k+1-1-i = k-i := by omega
  have hswap : k-(k-i) = i := by omega
  rw [hbase, hswap, Nat.dist_comm i (k-i)]
  ring

private theorem planeTotal_first (N : ℕ) : total PlaneAt 1 N = firstTotal N := by
  rw [moment_formula 1 N (by decide), firstTotal]
  congr 1
  funext k
  simp [source, show total PlaneAt 0 = cat from funext plane_count]

theorem mean_formula (N : ℕ) : raw 1 N = (firstTotal N : ℚ) / cat N := by
  rw [transfer, planeTotal_first]

theorem second_formula (N : ℕ) : raw 2 N = (secondTotal N : ℚ) / cat N := by
  rw [transfer, moment_formula 2 N (by decide)]
  have h : source 2 = fun k => 2*weighted 0 firstTotal firstTotal k +
      4*weighted 1 firstTotal cat k + weighted 2 cat cat k := by
    funext k
    simp [source, Finset.sum_range_succ, show total PlaneAt 0 = cat from funext plane_count,
      show total PlaneAt 1 = firstTotal from funext planeTotal_first,
      weighted_flip 1 cat firstTotal, Nat.choose]
    ring
  rw [secondTotal, h]

theorem variance_formula (N : ℕ) : raw 2 N - (raw 1 N)^2 =
    (secondTotal N : ℚ) / cat N - ((firstTotal N : ℚ) / cat N)^2 := by
  rw [mean_formula, second_formula]

theorem corrected (r N : ℕ) : correctedRaw r N = (scale N)^r * raw r N := by
  unfold correctedRaw raw total
  push_cast
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_pow]
  ring

theorem corrected_variance (N : ℕ) : correctedRaw 2 N - (correctedRaw 1 N)^2 =
    (scale N)^2 * (raw 2 N - (raw 1 N)^2) := by
  rw [corrected, corrected]
  ring

theorem triangular (p h k : ℕ) (U V : ℕ → ℕ) (hk : k < 2^h) :
    blocks (fun i => (U i : ℤ)) (fun i => (V i : ℤ)) p h 0 k = (weighted p U V k : ℤ) :=
  weighted_blocks p h k U V hk

/-- Every depth has at most one length-2^h multiplication budget. -/
theorem layer_bound (M : ℕ → ℕ) (h : ℕ)
    (hM : ∀ a b : ℕ, 0 < a → 0 < b → a * M b ≤ M (a*b)) :
    layerCost M h ≤ h * M (2^h) := by
  calc
    layerCost M h ≤ ∑ _j ∈ Finset.range h, M (2^h) := by
      unfold layerCost
      apply Finset.sum_le_sum
      intro j hj
      have hjh : j ≤ h := Nat.le_of_lt (Finset.mem_range.mp hj)
      have hp : (2:ℕ)^j * 2^(h-j) = 2^h := by rw [← pow_add, Nat.add_sub_of_le hjh]
      rw [← hp]
      exact hM _ _ (by positivity) (by positivity)
    _ = h * M (2^h) := by simp

end MomentSweep
