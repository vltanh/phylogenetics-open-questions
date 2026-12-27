module

public import LevelTwoMarkers.Sort

@[expose] public section

namespace LevelTwoMarkers

variable {L : Type}

lemma merge_pairs (cmp : L → L → Bool) (d : ℕ) (xs : List L) (hn : xs.Nodup)
    (p : L × L) (hp : p ∈ (tracedSort cmp d xs).2) :
    p.1 ∈ xs ∧ p.2 ∈ xs ∧ p.1 ≠ p.2 := by
  induction d generalizing xs with
  | zero => simp [tracedSort] at hp
  | succ d ih =>
    let a := xs.take (xs.length / 2)
    let b := xs.drop (xs.length / 2)
    have he : a ++ b = xs := List.take_append_drop ..
    have hn' := List.nodup_append.mp (show (a ++ b).Nodup by rwa [he])
    rw [tracedSort] at hp
    dsimp only at hp
    rw [← he]
    rcases List.mem_append.mp hp with h|h
    · rcases List.mem_append.mp h with ha|hb
      · obtain ⟨h₁,h₂,h₃⟩ := ih a hn'.1 ha
        exact ⟨List.mem_append_left _ h₁,List.mem_append_left _ h₂,h₃⟩
      · obtain ⟨h₁,h₂,h₃⟩ := ih b hn'.2.1 hb
        exact ⟨List.mem_append_right _ h₁,List.mem_append_right _ h₂,h₃⟩
    obtain ⟨h₁,h₂⟩ := merge_mem _ _ _ _ h
    have ha := (sort_perm cmp d a).subset h₁
    have hb := (sort_perm cmp d b).subset h₂
    exact ⟨List.mem_append_left _ ha,List.mem_append_right _ hb,hn'.2.2 _ ha _ hb⟩

lemma traced_order (cmp : L → L → Bool) (d : ℕ) (xs : List L) (hb : xs.length ≤ 2^d)
    (ht : ∀ x y z, cmp x y = true → cmp y z = true → cmp x z = true)
    (hc : ∀ x y, (cmp x y || cmp y x) = true) :
    (tracedSort cmp d xs).1.Pairwise (fun x y => cmp x y = true) := by
  induction d generalizing xs with
  | zero =>
    simp only [pow_zero] at hb
    simp only [tracedSort]
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj h
    omega
  | succ d ih =>
    rw [tracedSort]
    dsimp only
    exact List.pairwise_merge ht hc _ _ (ih _ (by
      rw [pow_succ] at hb; rw [List.length_take]; omega)) (ih _ (by
      rw [pow_succ] at hb; rw [List.length_drop]; omega))

variable [DecidableEq L]

lemma keep_one (xs : List L) (x y : L) (hn : xs.Nodup) (hx : x ∈ xs)
    (hy : y ∉ xs) : projectSide (comparisonPair x y) xs = [x] := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    obtain ⟨ha,hnd⟩ := List.nodup_cons.mp hn
    simp only [List.mem_cons,not_or] at hy
    rcases List.mem_cons.mp hx with rfl|hx
    · have he : projectSide (comparisonPair x y) xs = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        simp [comparisonPair, show b ≠ x by rintro rfl; contradiction,
          show b ≠ y by rintro rfl; exact hy.2 hb]
      simp [projectSide,comparisonPair] at he ⊢
      exact he
    · have hne : a ≠ x := by rintro rfl; contradiction
      simpa [projectSide,comparisonPair,hne,Ne.symm hy.1] using ih hnd hx hy.2

/-- Reading a two-label projection is the true comparison on its side. -/
theorem pair_rank {L : Type} [DecidableEq L] (xs : List L) (x y : L)
    (hn : xs.Nodup) (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    projectSide (comparisonPair x y) xs = [x,y] ↔ xs.idxOf x ≤ xs.idxOf y := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    obtain ⟨ha,hnd⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hx with rfl|hx
    · have hy' := (List.mem_cons.mp hy).resolve_left hne.symm
      have hk := keep_one xs y x hnd hy' ha
      have he : comparisonPair y x = comparisonPair x y := by
        ext z; simp [comparisonPair,or_comm]
      rw [he] at hk
      simp [projectSide,comparisonPair] at hk ⊢
      exact hk
    have hax : a ≠ x := by rintro rfl; contradiction
    rcases List.mem_cons.mp hy with rfl|hy
    · simp [projectSide,comparisonPair,hne.symm,List.idxOf_cons_ne xs hne.symm]
    have hay : a ≠ y := by rintro rfl; contradiction
    simpa [projectSide,comparisonPair,hax,hay,List.idxOf_cons_ne xs hax,
      List.idxOf_cons_ne xs hay] using ih hnd hx hy

end LevelTwoMarkers
