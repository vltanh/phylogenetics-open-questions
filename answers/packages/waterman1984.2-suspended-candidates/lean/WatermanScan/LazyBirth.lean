module
public import WatermanScan.Eager
public import WatermanScan.LazyProgram
@[expose] public noncomputable section
namespace WatermanScan

def sleepers (m i : ℕ) (strict : Bool) (k : ℕ) : Saved :=
  (List.range k).reverse.map (fun h => (h,wake m i h (h+1) strict))

theorem sleepers_succ (m i : ℕ) (strict : Bool) (k : ℕ) :
    sleepers m i strict (k+1) = (k,wake m i k (k+1) strict)::sleepers m i strict k := by
  simp [sleepers,List.range_succ,List.reverse_append]

theorem sleepers_origin (m i : ℕ) (strict : Bool) (k : ℕ) (e : ℕ×ℕ)
    (mem : e ∈ sleepers m i strict k) : e.1 < k := by
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp mem
  simpa only [List.mem_reverse,List.mem_range] using hh

theorem sleepers_asleep (m i : ℕ) (strict : Bool) (hm : 0 < m)
    (lo : 10*m ≤ i) (hi : i ≤ 11*m) (k : ℕ) (small : k ≤ 2*m-1)
    (e : ℕ×ℕ) (mem : e ∈ sleepers m i strict k) : 2*m+1 < e.2 := by
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp mem
  have hh : h < k := by simpa only [List.mem_reverse,List.mem_range] using hh
  cases strict <;> simp only [wake,turn,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem lazy_young (m i : ℕ) (strict : Bool) (hm : 0 < m)
    (lo : 10*m ≤ i) (hi : i ≤ 11*m) (j : ℕ) (positive : 1 ≤ j) (early : j ≤ 2*m) :
    (cell m i strict false j).saved = (j-1,j+1)::sleepers m i strict (j-1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases zero : j = 0
    · subst j
      simp [cell,replay,step,sleepers]
    · have prev := ih (by omega) (by omega)
      have old : j-1 < (j+1)-1 := by omega
      have tailOld := sleepers_origin m i strict (j-1)
      have sleep : ∀ e ∈ sleepers m i strict (j-1), j+1 < e.2 := by
        intro e he
        have := sleepers_asleep m i strict hm lo hi (j-1) (by omega) e he
        omega
      have wins : ∀ e ∈ (j-1,j+1)::sleepers m i strict (j-1),
          curve m i ((j+1)-1) (j+1) < curve m i e.1 (j+1) := by
        intro e he
        have less : e.1 < j := by
          rcases List.mem_cons.mp he with eq|mem
          · subst e; exact old
          · have := tailOld e mem; omega
        exact ordinary_fresh_lt m i (j+1) e.1 hm lo hi (by omega) early (by omega)
      have transition := step_sleeping_tail (16*m) (j+1) (j-1) (curve m i) strict
        (sleepers m i strict (j-1)) old tailOld sleep wins
      have cellEq : cell m i strict false (j+1) =
          step (16*m) (j+1) (curve m i) strict false ((j-1,j+1)::sleepers m i strict (j-1)) := by
        change step _ _ _ _ _ (cell m i strict false j).saved = _
        rw [prev]
      rw [cellEq,transition]
      simp only [Nat.add_sub_cancel]
      rw [ordinary_due m i (j-1) j strict hm lo hi (by omega) (by omega)]
      have next : sleepers m i strict j =
          (j-1,wake m i (j-1) j strict)::sleepers m i strict (j-1) := by
        simpa only [show j-1+1=j by omega] using sleepers_succ m i strict (j-1)
      simp only [Option.map_some,Option.toList_some,List.cons_append,List.nil_append,next]

end WatermanScan
