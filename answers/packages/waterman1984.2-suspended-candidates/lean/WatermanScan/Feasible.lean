module
public import WatermanScan.Defs
@[expose] public noncomputable section
namespace WatermanScan

theorem prefix_zero (m : ℕ) (hm : 0 < m) : «prefix» m 0 = 0 := by
  have ne : (0:ℕ) ≠ 2*m := by omega
  simp [«prefix»,ne]

theorem prefix_succ (m h : ℕ) (hm : 0 < m) (hh : h+1 ≤ 2*m) :
    «prefix» m (h+1) = «prefix» m h+sub m (h+1) := by
  have hne : h ≠ 2*m := by omega
  by_cases eq : h+1 = 2*m
  · have rel : (h:ℤ)+1 = 2*(m:ℤ) := by exact_mod_cast eq
    have scaled := congrArg (fun z : ℤ => (m:ℤ)^2*z) rel
    simp [«prefix»,sub,hne,eq,shock,slope,Nat.cast_add]
    nlinarith [scaled]
  · have lt : h+1 < 2*m := by omega
    simp [«prefix»,sub,hne,eq,lt,shock,slope,Nat.cast_add]
    ring

theorem prefix_sum (m h : ℕ) (hm : 0 < m) (hh : h ≤ 2*m) :
    ((List.range' 1 h).map (sub m)).sum = «prefix» m h := by
  induction h with
  | zero => simpa using (prefix_zero m hm).symm
  | succ h ih =>
    rw [List.range'_1_concat,List.map_append,List.sum_append]
    simp only [List.map_singleton,List.sum_singleton]
    rw [ih (by omega)]
    simpa [Nat.add_comm] using (prefix_succ m h hm hh).symm

theorem diagonal_prefix (m h : ℕ) (hm : 0 < m) (hh : h ≤ 2*m) : Reach m h h («prefix» m h) := by
  induction h with
  | zero => simpa only [prefix_zero m hm] using (Reach.start (m := m))
  | succ h ih =>
    have path := Reach.diagonal (ih (by omega))
    rwa [← prefix_succ m h hm hh] at path

/-- The manuscript's feasible path: one leading vertical gap, then every prefix diagonal. -/
theorem leading_gap_prefix (m d h : ℕ) (hm : 0 < m) (hd : 0 < d) (hh : h ≤ 2*m) :
    Reach m (d+h) h (gap m d+«prefix» m h) := by
  induction h with
  | zero =>
    simpa only [Nat.add_zero,Nat.zero_add,prefix_zero m hm,add_zero,zero_add] using
      (Reach.vertical (Reach.start (m := m)) hd)
  | succ h ih =>
    have path := Reach.diagonal (ih (by omega))
    simpa only [prefix_succ m h hm hh,Nat.add_assoc,add_assoc] using path

theorem first_prefix_feasible (m i h : ℕ) (hm : 0 < m) (lo : 10*m ≤ i) (hh : h ≤ 2*m) :
    Reach m i h («prefix» m h+gap m (i-h)) := by
  have positive : 0 < i-h := by omega
  have total : i-h+h = i := by omega
  simpa only [total,add_comm] using leading_gap_prefix m (i-h) h hm positive hh

theorem second_prefix_feasible (m i j h : ℕ) (hm : 0 < m) (lo : 10*m ≤ i)
    (hh : h ≤ 2*m) (past : 2*m < j) :
    Reach m i j («prefix» m h+gap m (i-h)+gap m (j-h)) := by
  have positive : 0 < j-h := by omega
  have total : h+(j-h) = j := by omega
  simpa only [total] using (Reach.horizontal (first_prefix_feasible m i h hm lo hh) positive)

end WatermanScan
