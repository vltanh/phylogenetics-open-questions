import PIPLength.AggregationDefs
import PIPLength.Suffix

namespace PIPLength

noncomputable section

theorem maxZero_nonneg (xs : List ℝ) : 0 ≤ maxZero xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih => exact le_trans ih (le_max_right _ _)

theorem maxZero_mem_le (xs : List ℝ) (a : ℝ) : a ∈ xs → a ≤ maxZero xs := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
      intro ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_max_left _ _
      · exact le_trans (ih ha) (le_max_right _ _)

theorem maxZero_le (xs : List ℝ) (B : ℝ) (hB : 0 ≤ B) :
    (∀ a ∈ xs, a ≤ B) → maxZero xs ≤ B := by
  induction xs with
  | nil => intro _; exact hB
  | cons a xs ih =>
      intro h
      exact max_le (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem maxZero_append (xs ys : List ℝ) :
    maxZero (xs ++ ys) = max (maxZero xs) (maxZero ys) := by
  induction xs with
  | nil => simpa only [List.nil_append, maxZero] using
      (max_eq_right (maxZero_nonneg ys)).symm
  | cons a xs ih =>
      simp only [List.cons_append, maxZero, ih]
      exact (max_assoc _ _ _).symm

theorem maxZero_mul_left (xs : List ℝ) (c : ℝ) (hc : 0 ≤ c) :
    maxZero (xs.map fun a => c * a) = c * maxZero xs := by
  induction xs with
  | nil => simp [maxZero]
  | cons a xs ih =>
      simp only [List.map_cons, maxZero, ih]
      exact (mul_max_of_nonneg _ _ hc).symm

theorem maxZero_mul_right (xs : List ℝ) (c : ℝ) (hc : 0 ≤ c) :
    maxZero (xs.map fun a => a * c) = maxZero xs * c := by
  induction xs with
  | nil => simp [maxZero]
  | cons a xs ih =>
      simp only [List.map_cons, maxZero, ih]
      exact (max_mul_of_nonneg _ _ hc).symm

theorem suffixBound_nonneg {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) (x : List α) (y : List β) (k : ℕ) :
    0 ≤ suffixBound w x y k := by
  exact div_nonneg (mul_nonneg (rawBest_nonneg w hw x y) (by positivity))
    (by positivity)

theorem frontier_scaled {α β : Type*} (w : Weights α β) (k : ℕ)
    (c : ℝ) (hc : 0 ≤ c) (xs : List (FrontierEntry α β)) :
    maxZero ((xs.map (FrontierEntry.scale c)).map (FrontierEntry.bound w k)) =
      c * maxZero (xs.map (FrontierEntry.bound w k)) := by
  simpa only [List.map_map, Function.comp_def, FrontierEntry.bound,
    FrontierEntry.scale, mul_assoc] using
    maxZero_mul_left (xs.map (FrontierEntry.bound w k)) c hc

/-- Expand exactly the legal prefix tree; no frontier-coverage premise is used. -/
theorem frontier_expansion {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) :
    ∀ (h k : ℕ) (x : List α) (y : List β),
      frontierUpper w h k x y =
        maxZero ((prefixFrontier w h k x y).map (FrontierEntry.bound w (k + h))) := by
  intro h
  induction h with
  | zero =>
      intro k x y
      simp only [frontierUpper, prefixFrontier, Nat.add_zero]
      split_ifs with he
      · simp [maxZero]
      · simpa only [List.map_cons, List.map_nil, maxZero, FrontierEntry.bound, one_mul]
          using (max_eq_left (suffixBound_nonneg w hw x y k)).symm
  | succ h ih =>
      intro k x y
      have he : k + (h + 1) = (k + 1) + h := by omega
      cases x with
      | nil =>
          cases y with
          | nil => simp [frontierUpper, prefixFrontier, maxZero]
          | cons b y =>
              have hc : 0 ≤ w.right b / ((k + 1 : ℕ) : ℝ) :=
                div_nonneg (hw.2.2 b) (by positivity)
              simp only [frontierUpper, prefixFrontier, he]
              rw [frontier_scaled w _ _ hc, ← ih (k + 1) [] y]
      | cons a x =>
          cases y with
          | nil =>
              have hc : 0 ≤ w.left a / ((k + 1 : ℕ) : ℝ) :=
                div_nonneg (hw.2.1 a) (by positivity)
              simp only [frontierUpper, prefixFrontier, he]
              rw [frontier_scaled w _ _ hc, ← ih (k + 1) x []]
          | cons b y =>
              have hm : 0 ≤ w.pair a b / ((k + 1 : ℕ) : ℝ) :=
                div_nonneg (hw.1 a b) (by positivity)
              have hl : 0 ≤ w.left a / ((k + 1 : ℕ) : ℝ) :=
                div_nonneg (hw.2.1 a) (by positivity)
              have hr : 0 ≤ w.right b / ((k + 1 : ℕ) : ℝ) :=
                div_nonneg (hw.2.2 b) (by positivity)
              simp only [frontierUpper, prefixFrontier, he, List.map_append, maxZero_append]
              rw [frontier_scaled w _ _ hm, frontier_scaled w _ _ hl,
                frontier_scaled w _ _ hr, ← ih (k + 1) x y,
                ← ih (k + 1) x (b :: y), ← ih (k + 1) (a :: x) y]

/-- Regroup a finite maximum by state. Unreached states contribute zero. -/
theorem maxZero_group_by {γ κ : Type*} [DecidableEq κ]
    (xs : List γ) (key : γ → κ) (value : γ → ℝ) (tail : κ → ℝ)
    (keys : List κ) (hcover : ∀ a ∈ xs, key a ∈ keys)
    (htail : ∀ q, 0 ≤ tail q) :
    maxZero (xs.map fun a => value a * tail (key a)) =
      maxZero (keys.map fun q => maxZero (groupedValues xs key value q) * tail q) := by
  apply le_antisymm
  · apply maxZero_le _ _ (maxZero_nonneg _)
    intro v hv
    rcases List.mem_map.mp hv with ⟨a, ha, rfl⟩
    have hv : value a ≤ maxZero (groupedValues xs key value (key a)) := by
      apply maxZero_mem_le
      exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp⟩, rfl⟩
    calc
      value a * tail (key a) ≤
          maxZero (groupedValues xs key value (key a)) * tail (key a) :=
        mul_le_mul_of_nonneg_right hv (htail (key a))
      _ ≤ maxZero (keys.map fun q => maxZero (groupedValues xs key value q) * tail q) := by
        apply maxZero_mem_le
        exact List.mem_map.mpr ⟨key a, hcover a ha, rfl⟩
  · apply maxZero_le _ _ (maxZero_nonneg _)
    intro v hv
    rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩
    rw [← maxZero_mul_right (groupedValues xs key value q) (tail q) (htail q)]
    apply maxZero_le _ _ (maxZero_nonneg _)
    intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    change u ∈ (xs.filter fun a => decide (key a = q)).map value at hu
    rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
    have hfa := List.mem_filter.mp ha
    have hkey : key a = q := by simpa using hfa.2
    apply maxZero_mem_le
    exact List.mem_map.mpr ⟨a, hfa.1, by rw [hkey]⟩

theorem frontier_grouping {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Weights α β) (hw : NonnegativeWeights w) (k : ℕ)
    (xs : List (FrontierEntry α β)) :
    maxZero (xs.map (FrontierEntry.bound w k)) = forwardScan w k xs := by
  have hcover : ∀ e ∈ xs, e.key ∈ frontierStates xs := by
    intro e he
    apply List.mem_dedup.mpr
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have h := maxZero_group_by xs FrontierEntry.key FrontierEntry.weight
    (fun q => suffixBound w q.1 q.2 k) (frontierStates xs) hcover
    (fun q => suffixBound_nonneg w hw q.1 q.2 k)
  change maxZero (xs.map (fun e => e.weight * suffixBound w e.left e.right k)) = _
  simpa only [FrontierEntry.key, forwardScan, prefixBest] using h

/-- Paper equation (scan): concrete recursive frontier equals one maximum per state. -/
theorem frontier_scan {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Weights α β) (hw : NonnegativeWeights w) (h k : ℕ)
    (x : List α) (y : List β) :
    frontierUpper w h k x y =
      forwardScan w (k + h) (prefixFrontier w h k x y) := by
  rw [frontier_expansion w hw, frontier_grouping w hw]

/-- The actual forward scan certifies every unprocessed alignment length. -/
theorem forward_scan_stopping_certificate {α β : Type*}
    [DecidableEq α] [DecidableEq β] (w : Weights α β)
    (hw : NonnegativeWeights w) (h : ℕ) (x : List α) (y : List β) (B : ℝ)
    (hcert : forwardScan w h (prefixFrontier w h 0 x y) ≤ B) :
    ∀ a : Alignment α β x y, h < a.columns → a.suffixScore w 0 ≤ B := by
  apply global_stopping_certificate w hw h 0 x y B
  simpa only [frontier_scan w hw, Nat.zero_add] using hcert

end
end PIPLength
