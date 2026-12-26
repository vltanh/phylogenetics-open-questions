module

public import LevelTwoMarkers.SortDefs
import all Init.Data.List.Sort.Basic

@[expose] public section

namespace LevelTwoMarkers

variable {L : Type}

lemma merge_cost (cmp : L → L → Bool) (xs ys : List L) :
    (mergeLog cmp xs ys).length ≤ xs.length + ys.length := by
  induction xs, ys using mergeLog.induct with
  | case1 => simp [mergeLog]
  | case2 => simp [mergeLog]
  | case3 x xs y ys ih ik =>
    rw [mergeLog,List.length_cons]
    split <;> simp only [List.length_cons] at * <;> omega

lemma merge_mem (cmp : L → L → Bool) (xs ys : List L) (p : L × L)
    (hp : p ∈ mergeLog cmp xs ys) : p.1 ∈ xs ∧ p.2 ∈ ys := by
  induction xs, ys using mergeLog.induct with
  | case1 => simp [mergeLog] at hp
  | case2 => simp [mergeLog] at hp
  | case3 x xs y ys ih ik =>
    rw [mergeLog,List.mem_cons] at hp
    rcases hp with rfl|hp
    · simp
    split at hp
    · exact ⟨List.mem_cons_of_mem x (ih hp).1,(ih hp).2⟩
    · exact ⟨(ik hp).1,List.mem_cons_of_mem y (ik hp).2⟩

lemma merge_same (cmp alt : L → L → Bool) (xs ys : List L)
    (h : ∀ p ∈ mergeLog cmp xs ys, alt p.1 p.2 = cmp p.1 p.2) :
    List.merge xs ys alt = List.merge xs ys cmp ∧ mergeLog alt xs ys = mergeLog cmp xs ys := by
  induction xs, ys using mergeLog.induct with
  | case1 => simp [mergeLog]
  | case2 => simp [mergeLog]
  | case3 x xs y ys ih ik =>
    rw [mergeLog] at h
    have he : alt x y = cmp x y := h _ (List.mem_cons_self)
    rw [List.merge,List.merge,mergeLog,mergeLog,he]
    by_cases hv : cmp x y = true
    · simp only [hv,ite_true] at *
      obtain ⟨hm,hl⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
      simp [hm,hl]
    · simp only [hv] at *
      obtain ⟨hm,hl⟩ := ik (fun p hp => h p (List.mem_cons_of_mem _ hp))
      simp [hm,hl]

lemma sort_perm (cmp : L → L → Bool) (d : ℕ) (xs : List L) :
    (tracedSort cmp d xs).1.Perm xs := by
  induction d generalizing xs with
  | zero => exact List.Perm.refl _
  | succ d ih =>
    rw [tracedSort]
    dsimp only
    exact (List.merge_perm_append _).trans
      (((ih _).append (ih _)).trans (by rw [List.take_append_drop]))

lemma sort_cost (cmp : L → L → Bool) (d : ℕ) (xs : List L) :
    (tracedSort cmp d xs).2.length ≤ xs.length * d := by
  induction d generalizing xs with
  | zero => simp [tracedSort]
  | succ d ih =>
    let a := xs.take (xs.length / 2)
    let b := xs.drop (xs.length / 2)
    have ht : a.length + b.length = xs.length := by rw [← List.length_append]; simp [a,b]
    have hm := merge_cost cmp (tracedSort cmp d a).1 (tracedSort cmp d b).1
    rw [(sort_perm ..).length_eq,(sort_perm ..).length_eq,ht] at hm
    rw [tracedSort]
    dsimp only
    rw [List.length_append,List.length_append,Nat.mul_succ]
    exact Nat.add_le_add ((Nat.add_le_add (ih a) (ih b)).trans (by rw [← Nat.add_mul,ht])) hm

/-- Agreement only on the exact run's requests suffices for the same output and trace. -/
theorem replay_sort {L : Type} (cmp alt : L → L → Bool) (d : ℕ) (xs : List L)
    (h : ∀ p ∈ (tracedSort cmp d xs).2, alt p.1 p.2 = cmp p.1 p.2) :
    tracedSort alt d xs = tracedSort cmp d xs := by
  induction d generalizing xs with
  | zero => rfl
  | succ d ih =>
    rw [tracedSort] at h
    dsimp only at h
    have ha := ih (xs.take (xs.length / 2))
      (fun p hp => h p (List.mem_append_left _ (List.mem_append_left _ hp)))
    have hb := ih (xs.drop (xs.length / 2))
      (fun p hp => h p (List.mem_append_left _ (List.mem_append_right _ hp)))
    have hg := merge_same cmp alt (tracedSort cmp d (xs.take (xs.length / 2))).1
      (tracedSort cmp d (xs.drop (xs.length / 2))).1
      (fun p hp => h p (List.mem_append_right _ hp))
    rw [tracedSort,tracedSort]
    dsimp only
    rw [ha,hb,hg.1,hg.2]

end LevelTwoMarkers
