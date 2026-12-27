module
public import WatermanScan.Program
@[expose] public noncomputable section
namespace WatermanScan

theorem step_sleeping_tail (n j h : ℕ) (score : ℕ → ℕ → ℤ) (strict : Bool) (tail : Saved)
    (old : h < j-1) (tailOld : ∀ e ∈ tail, e.1 < h) (sleep : ∀ e ∈ tail, j < e.2)
    (wins : ∀ e ∈ (h,j)::tail, score (j-1) j < score e.1 j) :
    step n j score strict false ((h,j)::tail) =
      ⟨j-1,[h],(j-1,j+1)::
        (((((List.range (n-j)).map (fun d => j+1+d)).find? (fun t =>
          if strict then decide (score h t < score (j-1) t)
          else decide (score h t ≤ score (j-1) t))).map (fun t => (h,t))).toList++tail)⟩ := by
  have fold := fresh_fold n j score ((h,j)::tail) wins
  have asleep : tail.filter (fun e => decide (e.2 ≤ j)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simp only [Bool.not_eq_true,decide_eq_false_iff_not]
    have := sleep e he
    omega
  have wh := wins (h,j) (by simp)
  dsimp only [step]
  rw [fold]
  simp only [Bool.false_and,Bool.false_eq_true,ite_false,ite_true,
    List.filter_cons,le_refl,decide_true,asleep,List.map_cons,List.map_nil,Prod.fst,
    List.filterMap_cons,show ¬h > j-1 by omega,List.mem_singleton,wh,and_self]
  have rest : tail.filterMap (fun e =>
      if e.1 > j-1 then none else if e.1 = h ∧ score (j-1) j < score e.1 j then
        ((((List.range (n-j)).map (fun d => j+1+d)).find? (fun t =>
          if strict then decide (score e.1 t < score (j-1) t)
          else decide (score e.1 t ≤ score (j-1) t))).map (fun t => (e.1,t)))
      else some e) = tail := by
    conv_rhs => rw [← List.map_id tail]
    apply List.filterMap_eq_map_iff_forall_eq_some.mpr
    intro e he
    have th := tailOld e he
    simp only [show ¬e.1 > j-1 by omega,ite_false,show e.1 ≠ h by omega,false_and,id_eq]
  rw [rest]
  generalize qEq : (((List.range (n-j)).map (fun d => j+1+d)).find? (fun t =>
    if strict then decide (score h t < score (j-1) t)
    else decide (score h t ≤ score (j-1) t))).map (fun t => (h,t)) = q
  cases q <;> rfl

theorem step_fixed (n j b due : ℕ) (score : ℕ → ℕ → ℤ) (strict : Bool) (tail : Saved)
    (awake : due ≤ j) (old : b < j-1) (tailOld : ∀ e ∈ tail, e.1 < b)
    (wins : ∀ e ∈ tail, score b j < score e.1 j)
    (freshAbove : ∀ e ∈ (b,due)::tail, score e.1 j < score (j-1) j) :
    step n j score strict false ((b,due)::tail) =
      ⟨b,((((b,due)::tail).filter (fun e => decide (e.2 ≤ j))).map Prod.fst),(b,due)::tail⟩ := by
  have first := freshAbove (b,due) (by simp)
  have fold : ((((b,due)::tail).filter (fun e => decide (e.2 ≤ j))).map Prod.fst).foldl
      (fun a h => if score h j < score a j ∨ (score h j = score a j ∧ h < a) then h else a) (j-1) = b := by
    simp only [List.filter_cons,awake,decide_true,ite_true,List.map_cons,List.foldl_cons,Prod.fst,
      if_pos (Or.inl first)]
    apply fold_stable
    intro h mem
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    exact wins e (List.mem_filter.mp he).1
  dsimp only [step]
  rw [fold]
  simp only [Bool.false_and,Bool.false_eq_true,ite_false,show b ≠ j-1 by omega]
  congr 1
  conv_rhs => rw [← List.map_id ((b,due)::tail)]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro e he
  have below : e.1 ≤ b := by
    rcases List.mem_cons.mp he with eq|mem
    · subst e; rfl
    · exact (tailOld e mem).le
  have above := freshAbove e he
  simp only [show ¬e.1 > b by omega,ite_false,show ¬score (j-1) j < score e.1 j by omega,
    and_false,id_eq]

end WatermanScan
