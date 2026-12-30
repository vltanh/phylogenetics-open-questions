module

public import SparseBirooted.Dense

@[expose] public section

namespace SparseBirooted

variable {α : Type}

private theorem crossing (a b c d : α) (T : Tree α) (hu : T.Unique)
    (h : T.Clade a b c d) (k : T.Clade a c b d) : False := by
  induction T with
  | leaf v => exact h.2.2.1 k.2.1
  | fork l r hl hr =>
    have hb := (clade_pair _ _ _ _ _ h).2
    have hc := (clade_pair _ _ _ _ _ k).2
    rcases h with h|h|h
    · exact h.2.2.1 hc
    · rcases k with k|k|k
      · exact k.2.2.1 hb
      · exact hl hu.1 h k
      · exact hu.2.2 a (clade_pair _ _ _ _ _ h).1 (clade_pair _ _ _ _ _ k).1
    · rcases k with k|k|k
      · exact k.2.2.1 hb
      · exact hu.2.2 a (clade_pair _ _ _ _ _ k).1 (clade_pair _ _ _ _ _ h).1
      · exact hr hu.2.1 h k

private theorem reverse_inside (a b c d : α) (T : Tree α) (h : T.Clade a b c d) :
    T.Clade b a c d := by
  induction T with
  | leaf v => exact ⟨h.2.1,h.1,h.2.2⟩
  | fork l r hl hr =>
    rcases h with h|h|h
    · exact .inl ⟨h.2.1,h.1,h.2.2⟩
    · exact .inr (.inl (hl h))
    · exact .inr (.inr (hr h))

private theorem reverse_outside (a b c d : α) (T : Tree α) (h : T.Clade a b c d) :
    T.Clade a b d c := by
  induction T with
  | leaf v => exact ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩
  | fork l r hl hr =>
    rcases h with h|h|h
    · exact .inl ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩
    · exact .inr (.inl (hl h))
    · exact .inr (.inr (hr h))

/-- `thm:floor` Distinct resolutions of the same four taxa cannot coexist. -/
theorem incompatible_splits (a b c d : α) (T : Tree α) (hu : T.Unique)
    (h : Displays T ⟨a,b,c,d⟩) : ¬ Displays T ⟨a,c,b,d⟩ := by
  intro k
  rcases h.2.2.2.2 with h|h <;> rcases k.2.2.2.2 with k|k
  · exact crossing _ _ _ _ _ hu h k
  · exact crossing _ _ _ _ _ hu (reverse_inside _ _ _ _ _ (reverse_outside _ _ _ _ _ h)) k
  · exact crossing _ _ _ _ _ hu h (reverse_inside _ _ _ _ _ (reverse_outside _ _ _ _ _ k))
  · exact crossing _ _ _ _ _ hu (reverse_inside _ _ _ _ _ (reverse_outside _ _ _ _ _ h))
      (reverse_inside _ _ _ _ _ (reverse_outside _ _ _ _ _ k))

variable [DecidableEq α]

/-- `thm:floor` Every active input at or below the one-sixth bound is consistent. -/
theorem joint_floor (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (h : 6 * max (occurrences x Q) (occurrences y Q) ≤ L.length) :
    Consistent L Q := by
  have he : Consistent L [] := by
    rw [ignore_unused L [] (fun v => decide (v = x)) x g.first (by simp) (by simp)]
    exact ⟨.leaf x,trivial,fun a => by
      simp [Tree.Mem]; exact fun h => h.symm ▸ g.first, by simp⟩
  rw [core_records L Q x y g]
  have hk := (kernel_size L Q x y g).2
  unfold slack at hk
  cases ht : core Q x y with
  | nil => exact he
  | cons t ts =>
    rw [ht,List.length_cons] at hk
    have hts : ts = [] := List.length_eq_zero_iff.mp (by omega)
    subst ts
    have hm : t ∈ Q := (List.mem_filter.mp
      (show t ∈ core Q x y by rw [ht]; exact List.mem_cons_self)).1
    exact (private_quartet L [] t (g.valid t hm) (g.listed t hm) t.a
      (.inl rfl) (by simp)).mpr he

private def tips : List Nat := [0,1,2,3,4,5,6,7,8,9,10]

private def obstruction : List (Quartet Nat) :=
  [⟨0,2,3,4⟩,⟨0,3,2,4⟩,⟨1,5,6,7⟩,⟨1,8,9,10⟩]

private theorem obstruction_active : Active tips obstruction 0 1 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_⟩
  · simp [obstruction,Quartet.Valid]
  · simp [obstruction,Quartet.Uses,tips]
  · simp [obstruction,Quartet.Uses]
  · simp [obstruction,Quartet.Uses,tips]

/-- `thm:floor` Inconsistent active instances occur one unit above the joint bound at unbounded sizes. -/
theorem beyond_floor (p : Nat) :
    ∃ (L : List (Expanded Nat)) (Q : List (Quartet (Expanded Nat))) (x y : Expanded Nat),
      Active L Q x y ∧ Q.Nodup ∧ singleCover Q x y ∧
      L.length = 11 + 6*p ∧ 6 * max (occurrences x Q) (occurrences y Q) = L.length + 1 ∧
      ¬ Consistent L Q := by
  have g := obstruction_active
  refine ⟨balancedTaxa tips p,balancedInput obstruction 0 1 p,.inl 0,.inl 1,
    balanced_active _ _ _ _ g p, balanced_nodup _ _ _ _ g (by decide) p,
    balanced_single _ 0 1 (by decide) (by simp [singleCover,obstruction,Quartet.Uses]) p,?_⟩
  obtain ⟨hx,hy⟩ := balance_frequency obstruction 0 1 (by decide) p
  rw [hx,hy,(balance_size tips obstruction 0 1 p).1,balanced_equivalence _ _ _ _ g p,
    show tips.length = 11 by rfl, show occurrences 0 obstruction = 2 by decide,
    show occurrences 1 obstruction = 2 by decide]
  refine ⟨rfl,by omega,?_⟩
  rintro ⟨T,hu,_,hd⟩
  exact incompatible_splits 0 2 3 4 T hu (hd _ (by simp [obstruction])) (hd _ (by simp [obstruction]))

end SparseBirooted
