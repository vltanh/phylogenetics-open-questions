module
public import WatermanScan.Scores
public import WatermanScan.Program
@[expose] public noncomputable section
namespace WatermanScan
open scoped BigOperators

theorem ordinary_due (m i h l : ℕ) (strict : Bool) (hm : 0 < m)
    (lo : 10*m ≤ i) (hi : i ≤ 11*m) (hl : h < l) (small : l < 2*m) :
    (((List.range (16*m-(l+1))).map (fun d => l+1+1+d)).find? (fun t =>
      if strict then decide (curve m i h t < curve m i l t)
      else decide (curve m i h t ≤ curve m i l t))) = some (wake m i h l strict) := by
  have eq := List.find?_congr
    (p₁ := fun t => if strict then decide (curve m i h t < curve m i l t) else decide (curve m i h t ≤ curve m i l t))
    (l := (List.range (16*m-(l+1))).map (fun d => l+1+1+d)) (p₂ := fun t => decide (wake m i h l strict ≤ t)) rfl
    (fun t mem => by
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
      exact ordinary_crossing m i h l (l+1+1+d) strict hm lo hi hl small (by omega))
  rw [eq]
  have bounds := wake_bounds m i h l strict hm lo hi hl small
  exact find_future_threshold (16*m) (l+1) _ bounds.1 (by omega)

theorem eager_state (m i : ℕ) (strict : Bool) (hm : 0 < m)
    (lo : 10*m ≤ i) (hi : i ≤ 11*m) (j : ℕ) (early : j ≤ 2*m) :
    (cell m i strict true j).saved.map Prod.fst = (List.range j).reverse ∧
    (cell m i strict true j).probed.length = j-1 := by
  induction j with
  | zero => simp [cell,replay]
  | succ j ih =>
    have prev := (ih (by omega)).1
    let pool := (cell m i strict true j).saved
    have indices : pool.map Prod.fst = (List.range j).reverse := prev
    have old : ∀ e ∈ pool, e.1 < (j+1)-1 := by
      intro e he
      have mem : e.1 ∈ pool.map Prod.fst := List.mem_map.mpr ⟨e,he,rfl⟩
      rw [indices] at mem
      simpa only [List.mem_reverse,List.mem_range,Nat.add_sub_cancel] using mem
    have wins : ∀ e ∈ pool, curve m i ((j+1)-1) (j+1) < curve m i e.1 (j+1) := by
      intro e he
      exact ordinary_fresh_lt m i (j+1) e.1 hm lo hi (by have := old e he; omega) early (old e he)
    have future : ∀ e ∈ pool, ∃ t,
      (((List.range (16*m-(j+1))).map (fun d => j+1+1+d)).find? (fun t =>
        if strict then decide (curve m i e.1 t < curve m i ((j+1)-1) t)
        else decide (curve m i e.1 t ≤ curve m i ((j+1)-1) t))) = some t := by
      intro e he
      refine ⟨wake m i e.1 j strict,?_⟩
      simpa only [Nat.add_sub_cancel] using ordinary_due m i e.1 j strict hm lo hi (by have := old e he; omega) (by omega)
    have transition := eager_indices (16*m) (j+1) (curve m i) strict pool old wins future
    have cellEq : cell m i strict true (j+1) = step (16*m) (j+1) (curve m i) strict true pool := rfl
    rw [cellEq]
    constructor
    · rw [transition.2,indices,List.range_succ,List.reverse_append]
      simp
    · rw [transition.1]
      have lengths := congrArg List.length indices
      simpa only [List.length_map,List.length_reverse,List.length_range,Nat.add_sub_cancel] using lengths

theorem eager_count (m : ℕ) (hm : 0 < m) (strict : Bool) :
    early m strict = (m+1)*(2*m)*(2*m-1)/2 := by
  have terms : ∀ a ∈ Finset.range (m+1), ∀ b ∈ Finset.range (2*m),
      (cell m (10*m+a) strict true (1+b)).probed.length = b := by
    intro a ha b hb
    have ha := Finset.mem_range.mp ha
    have hb := Finset.mem_range.mp hb
    simpa only [Nat.add_sub_cancel_left] using
      (eager_state m (10*m+a) strict hm (by omega) (by omega) (1+b) (by omega)).2
  unfold early
  simp_rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => terms a ha b hb))]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [Nat.mul_assoc,← Finset.sum_range_id_mul_two (2*m),← Nat.mul_assoc,
    Nat.mul_div_cancel _ (by omega : 0 < 2)]
  norm_cast

end WatermanScan
