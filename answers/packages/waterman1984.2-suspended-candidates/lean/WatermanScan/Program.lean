module
public import WatermanScan.Defs
@[expose] public noncomputable section
namespace WatermanScan

def pick (H : ℕ → ℤ) (a h : ℕ) :=
  if H h < H a ∨ (H h = H a ∧ h < a) then h else a

theorem fold_stable (H : ℕ → ℤ) (a : ℕ) (xs : List ℕ)
    (wins : ∀ h ∈ xs, H a < H h) : xs.foldl (pick H) a = a := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    have wh := wins h (by simp)
    have no : ¬(H h < H a ∨ (H h = H a ∧ h < a)) := by omega
    simp only [List.foldl_cons,pick,if_neg no]
    exact ih (fun h hh => wins h (by simp [hh]))

theorem fresh_fold (n j : ℕ) (score : ℕ → ℕ → ℤ) (pool : Saved)
    (wins : ∀ e ∈ pool, score (j-1) j < score e.1 j) :
    ((pool.filter (fun e => decide (e.2 ≤ j))).map Prod.fst).foldl
      (fun a h => if score h j < score a j ∨ (score h j = score a j ∧ h < a) then h else a) (j-1) = j-1 := by
  apply fold_stable
  intro h mem
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  exact wins e (List.mem_filter.mp he).1

theorem find_range_threshold (start count due : ℕ) (lo : start ≤ due) (hi : due < start+count) :
    (List.range' start count).find? (fun t => decide (due ≤ t)) = some due := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    rw [List.range'_succ]
    by_cases eq : due = start
    · simp [eq]
    · have notLe : ¬due ≤ start := by omega
      simp only [List.find?_cons,decide_eq_false notLe,Bool.false_eq_true,ite_false]
      apply ih <;> omega

theorem find_future_threshold (n j due : ℕ) (lo : j < due) (hi : due ≤ n) :
    ((List.range (n-j)).map (fun d => j+1+d)).find? (fun t => decide (due ≤ t)) = some due := by
  rw [← List.range'_eq_map_range]
  exact find_range_threshold (j+1) (n-j) due (by omega) (by omega)

theorem step_eager (n j : ℕ) (score : ℕ → ℕ → ℤ) (strict : Bool) (pool : Saved)
    (old : ∀ e ∈ pool, e.1 < j-1)
    (wins : ∀ e ∈ pool, score (j-1) j < score e.1 j) :
    step n j score strict true pool =
      ⟨j-1,pool.map Prod.fst,(j-1,j+1)::pool.filterMap (fun e =>
        (((List.range (n-j)).map (fun d => j+1+d)).find? (fun t =>
          if strict then decide (score e.1 t < score (j-1) t)
          else decide (score e.1 t ≤ score (j-1) t))).map (fun t => (e.1,t)))⟩ := by
  have fold := fresh_fold n j score pool wins
  simp only [step,fold,decide_true,Bool.true_and,ite_true]
  congr 2
  apply List.filterMap_congr rfl
  intro e he
  have oh := old e he
  have wh := wins e he
  have mem : e.1 ∈ pool.map Prod.fst := List.mem_map.mpr ⟨e,he,rfl⟩
  simp only [show ¬e.1 > j-1 by omega,ite_false,mem,wh,and_self,ite_true]

theorem eager_indices (n j : ℕ) (score : ℕ → ℕ → ℤ) (strict : Bool) (pool : Saved)
    (old : ∀ e ∈ pool, e.1 < j-1)
    (wins : ∀ e ∈ pool, score (j-1) j < score e.1 j)
    (future : ∀ e ∈ pool, ∃ t,
      (((List.range (n-j)).map (fun d => j+1+d)).find? (fun t =>
        if strict then decide (score e.1 t < score (j-1) t)
        else decide (score e.1 t ≤ score (j-1) t))) = some t) :
    (step n j score strict true pool).probed = pool.map Prod.fst ∧
    (step n j score strict true pool).saved.map Prod.fst = (j-1)::pool.map Prod.fst := by
  rw [step_eager n j score strict pool old wins]
  refine ⟨rfl,?_⟩
  simp only [List.map_cons,Prod.fst]
  congr 1
  rw [List.map_filterMap]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro e he
  obtain ⟨t,eq⟩ := future e he
  simp only [eq,Option.map_some]

end WatermanScan
