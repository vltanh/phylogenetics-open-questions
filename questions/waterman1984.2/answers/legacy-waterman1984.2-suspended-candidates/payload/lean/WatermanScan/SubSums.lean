module
public import WatermanScan.GapSums
@[expose] public noncomputable section
namespace WatermanScan

def laterCount (m : ℕ) (xs : List ℕ) : ℕ := xs.countP (fun r => decide (2*m < r))

theorem special_count (m : ℕ) (xs : List ℕ) (nd : xs.Nodup) :
    xs.countP (fun r => decide (r = 2*m)) ≤ 1 := by
  have eq : (fun r : ℕ => decide (r = 2*m)) = (fun r => r == 2*m) := by
    funext r
    by_cases h : r = 2*m <;> simp [h]
  rw [eq]
  simpa only [List.count] using (List.nodup_iff_count_le_one.mp nd) (2*m)

theorem sub_adjusted_point (m r : ℕ) :
    -(28*(m:ℤ))-shock m*(if r = 2*m then 1 else 0)+
      (2*opener m-2*slope m)*(if 2*m < r then 1 else 0) ≤ sub m r-2*slope m := by
  by_cases early : r < 2*m
  · have ne : r ≠ 2*m := by omega
    have notLate : ¬2*m < r := by omega
    simp [sub,early,ne,notLate,slope]
    ring_nf <;> norm_num
  · by_cases equal : r = 2*m
    · simp [sub,early,equal,shock,slope]
      ring_nf <;> norm_num <;> norm_num
    · have late : 2*m < r := by omega
      simp [sub,early,equal,late,shock,slope,opener]
      nlinarith [Nat.cast_nonneg (α := ℤ) m]

theorem adjusted_sub_sum (m : ℕ) (xs : List ℕ) (nd : xs.Nodup) :
    -(28*(m:ℤ))*xs.length-shock m+
      (2*opener m-2*slope m)*laterCount m xs ≤
        (xs.map (sub m)).sum-2*slope m*xs.length := by
  have points := List.sum_le_sum (fun r (_ : r ∈ xs) => sub_adjusted_point m r)
  have splitLeft :
      (xs.map (fun r => -(28*(m:ℤ))-shock m*(if r = 2*m then 1 else 0)+
        (2*opener m-2*slope m)*(if 2*m < r then 1 else 0))).sum =
      -(28*(m:ℤ))*xs.length-shock m*(xs.countP (fun r => decide (r=2*m)):ℤ)+
        (2*opener m-2*slope m)*laterCount m xs := by
    clear nd points
    induction xs with
    | nil => simp [laterCount]
    | cons r xs ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih]
      by_cases same : r = 2*m <;> by_cases late : 2*m < r <;>
        simp [laterCount,List.countP_cons,same,late] <;> ring
  have splitRight : (xs.map (fun r => sub m r-2*slope m)).sum =
      (xs.map (sub m)).sum-2*slope m*xs.length := by
    clear nd points splitLeft
    induction xs with
    | nil => simp
    | cons r xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      rw [ih]
      ring
  rw [splitLeft,splitRight] at points
  have hit : (xs.countP (fun r => decide (r=2*m)):ℤ) ≤ 1 := by exact_mod_cast special_count m xs nd
  have shockpos : 0 ≤ shock m := by unfold shock; positivity
  nlinarith

end WatermanScan
