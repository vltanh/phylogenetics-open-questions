module
public import WatermanScan.LazyBirth
public import WatermanScan.Exceptional
@[expose] public noncomputable section
namespace WatermanScan
open scoped BigOperators

def persistent (m i : ℕ) (strict : Bool) : Saved :=
  (2*m,2*m+2)::sleepers m i strict (2*m-1)

theorem last_due_none (m i : ℕ) (strict : Bool) (hm : 0 < m)
    (lo : 10*m ≤ i) (hi : i ≤ 11*m) :
    (((List.range (16*m-(2*m+1))).map (fun d => 2*m+1+1+d)).find? (fun t =>
      if strict then decide (curve m i (2*m-1) t < curve m i (2*m) t)
      else decide (curve m i (2*m-1) t ≤ curve m i (2*m) t))) = none := by
  apply List.find?_eq_none.mpr
  intro t mem
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
  have hd := List.mem_range.mp hd
  have less := last_never_crosses m i (2*m+1+1+d) hm lo hi (by omega) (by omega)
  cases strict <;> simp only [Bool.false_eq_true,ite_false,ite_true,decide_eq_true_eq] <;> omega

theorem lazy_exceptional (m i : ℕ) (strict : Bool) (hm : 0 < m)
    (lo : 10*m ≤ i) (hi : i ≤ 11*m) :
    (cell m i strict false (2*m+1)).saved = persistent m i strict := by
  have prev := lazy_young m i strict hm lo hi (2*m) (by omega) (le_refl _)
  have old : 2*m-1 < (2*m+1)-1 := by omega
  have tailOld := sleepers_origin m i strict (2*m-1)
  have sleep : ∀ e ∈ sleepers m i strict (2*m-1), 2*m+1 < e.2 :=
    sleepers_asleep m i strict hm lo hi (2*m-1) (le_refl _)
  have wins : ∀ e ∈ (2*m-1,2*m+1)::sleepers m i strict (2*m-1),
      curve m i ((2*m+1)-1) (2*m+1) < curve m i e.1 (2*m+1) := by
    intro e he
    have small : e.1 < 2*m := by
      rcases List.mem_cons.mp he with eq|mem
      · subst e; omega
      · have := tailOld e mem; omega
    have bound := (exceptional_bounds m i e.1 (2*m+1) hm lo hi small (by omega) (by omega)).1
    simpa only [Nat.add_sub_cancel] using (show curve m i (2*m) (2*m+1) < curve m i e.1 (2*m+1) by omega)
  have transition := step_sleeping_tail (16*m) (2*m+1) (2*m-1) (curve m i) strict
    (sleepers m i strict (2*m-1)) old tailOld sleep wins
  change (step (16*m) (2*m+1) (curve m i) strict false (cell m i strict false (2*m)).saved).saved = _
  rw [prev,transition]
  simp only [Nat.add_sub_cancel]
  rw [last_due_none m i strict hm lo hi]
  rfl

theorem stable_transition (m i j : ℕ) (strict : Bool) (hm : 0 < m)
    (lo : 10*m ≤ i) (hi : i ≤ 11*m) (past : 2*m+1 < j) (endj : j ≤ 9*m) :
    step (16*m) j (curve m i) strict false (persistent m i strict) =
      ⟨2*m,((persistent m i strict).filter (fun e => decide (e.2 ≤ j))).map Prod.fst,
        persistent m i strict⟩ := by
  apply step_fixed
  · omega
  · omega
  · intro e he
    have := sleepers_origin m i strict (2*m-1) e he
    omega
  · intro e he
    have small := sleepers_origin m i strict (2*m-1) e he
    have bound := (exceptional_bounds m i e.1 j hm lo hi (by omega) (by omega) endj).1
    omega
  · intro e he
    have small : e.1 ≤ 2*m := by
      rcases List.mem_cons.mp he with eq|mem
      · subst e; exact le_refl _
      · have := sleepers_origin m i strict (2*m-1) e mem; omega
    exact later_fresh_above m i j e.1 hm lo hi small past endj

theorem lazy_saved (m i : ℕ) (strict : Bool) (hm : 0 < m)
    (lo : 10*m ≤ i) (hi : i ≤ 11*m) (j : ℕ) (past : 2*m+1 ≤ j) (endj : j ≤ 9*m) :
    (cell m i strict false j).saved = persistent m i strict := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases first : j+1 = 2*m+1
    · rw [first]
      exact lazy_exceptional m i strict hm lo hi
    · have prev := ih (by omega) (by omega)
      change (step (16*m) (j+1) (curve m i) strict false (cell m i strict false j).saved).saved = _
      rw [prev,stable_transition m i (j+1) strict hm lo hi (by omega) endj]

theorem lazy_probed (m i j : ℕ) (strict : Bool) (hm : 0 < m)
    (lo : 10*m ≤ i) (hi : i ≤ 11*m) (past : 2*m+1 < j) (endj : j ≤ 9*m) :
    (cell m i strict false j).probed =
      ((persistent m i strict).filter (fun e => decide (e.2 ≤ j))).map Prod.fst := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  change (step (16*m) (k+1) (curve m i) strict false (cell m i strict false k).saved).probed = _
  rw [lazy_saved m i strict hm lo hi k (by omega) (by omega),
    stable_transition m i (k+1) strict hm lo hi past endj]

theorem persistent_awake (m i : ℕ) (strict : Bool) (hm : 0 < m)
    (lo : 10*m ≤ i) (hi : i ≤ 11*m) (e : ℕ×ℕ) (mem : e ∈ persistent m i strict) : e.2 ≤ 8*m := by
  rcases List.mem_cons.mp mem with eq|mem
  · subst e; omega
  · obtain ⟨h,hh,rfl⟩ := List.mem_map.mp mem
    have hh : h < 2*m-1 := by simpa only [List.mem_reverse,List.mem_range] using hh
    exact (wake_bounds m i h (h+1) strict hm lo hi (by omega) (by omega)).2

theorem lazy_probed_length (m i j : ℕ) (strict : Bool) (hm : 0 < m)
    (lo : 10*m ≤ i) (hi : i ≤ 11*m) (past : 8*m ≤ j) (endj : j ≤ 9*m) :
    (cell m i strict false j).probed.length = 2*m := by
  rw [lazy_probed m i j strict hm lo hi (by omega) endj]
  have allAwake : (persistent m i strict).filter (fun e => decide (e.2 ≤ j)) = persistent m i strict := by
    apply List.filter_eq_self.mpr
    intro e he
    simp only [decide_eq_true_eq]
    have := persistent_awake m i strict hm lo hi e he
    omega
  rw [allAwake]
  simp only [persistent,sleepers,List.length_map,List.length_cons,List.length_reverse,List.length_range]
  omega

theorem lazy_count (m : ℕ) (hm : 0 < m) (strict : Bool) :
    rectangle m strict = (m+1)^2*(2*m) := by
  have terms : ∀ a ∈ Finset.range (m+1), ∀ b ∈ Finset.range (m+1),
      (cell m (10*m+a) strict false (8*m+b)).probed.length = 2*m := by
    intro a ha b hb
    have ha := Finset.mem_range.mp ha
    have hb := Finset.mem_range.mp hb
    exact lazy_probed_length m (10*m+a) (8*m+b) strict hm (by omega) (by omega) (by omega) (by omega)
  unfold rectangle
  simp_rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => terms a ha b hb))]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
  ring

end WatermanScan
