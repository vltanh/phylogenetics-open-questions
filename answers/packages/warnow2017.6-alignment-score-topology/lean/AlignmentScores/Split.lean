module
public import AlignmentScores.Parsimony

@[expose] public noncomputable section
open AlignmentScores Finset
namespace AlignmentScoresProof
attribute [local instance] Classical.propDecidable

section
variable {n r : ℕ} (f : Column n r)

private def cut (t : Tree n) (a : Fin r) :=
  t.leaves.toFinset.filter (fun i => f i ≠ some a)

private lemma cost_zero (full : ∀ i, f i ≠ none) (t : Tree n) (a : Fin r) (h : pare f t a = 0) :
    ∀ i ∈ t.leaves, f i = some a := by
  induction t with
  | leaf i =>
    intro j hj
    obtain rfl := List.mem_singleton.mp hj
    have positive := j.isLt
    simp only [pare,full,false_or] at h
    split at h
    · assumption
    · omega
  | fork l u hl hu =>
    obtain ⟨x,y,c⟩ := fork_eq f l u a
    rw [h] at c
    have ax : x = a := by by_contra ne; rw [ite_eq_right ne] at c; omega
    have ay : y = a := by by_contra ne; rw [ite_eq_right ne] at c; omega
    subst x y
    intro i hi
    rcases List.mem_append.mp hi with x|y
    · exact hl (by omega) i x
    · exact hu (by omega) i y

private lemma cut_empty (full : ∀ i, f i ≠ none) (t : Tree n) (a y : Fin r)
    (zero : pare f t y + (if y = a then 0 else 1) = 0) : cut f t a = ∅ := by
  have eq : y = a := by split at zero <;> first | assumption | omega
  subst y
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨hi,bad⟩ := mem_filter.mp hi
  exact bad (cost_zero f full t a (by omega) i (List.mem_toFinset.mp hi))

private lemma cost_one (full : ∀ i, f i ≠ none) (hn : 2 ≤ n) (t : Tree n) (a : Fin r)
    (h : pare f t a ≤ 1) : cut f t a = ∅ ∨ cut f t a ∈ t.edgeClades := by
  induction t with
  | leaf i =>
    have eq : f i = some a := by
      simp only [pare,full,false_or] at h
      split at h <;> first | assumption | omega
    exact .inl (by simp [cut,Tree.leaves,eq])
  | fork l u hl hu =>
    obtain ⟨x,y,c⟩ := fork_eq f l u a
    have aux (t : Tree n) (b : Fin r)
        (ih : pare f t a ≤ 1 → cut f t a = ∅ ∨ cut f t a ∈ t.edgeClades)
        (cost : pare f t b + (if b = a then 0 else 1) ≤ 1) :
        cut f t a = ∅ ∨ cut f t a = t.leaves.toFinset ∨ cut f t a ∈ t.edgeClades := by
      by_cases same : b = a
      · subst b
        exact (ih (by omega)).imp_right Or.inr
      · rw [ite_eq_right same] at cost
        refine Or.inr (Or.inl (filter_true_of_mem ?_))
        intro i hi eq
        have := cost_zero f full t b (by omega) i (List.mem_toFinset.mp hi)
        exact same (Option.some.inj (this.symm.trans eq))
    have join : cut f (l.fork u) a = cut f l a ∪ cut f u a := by
      simp [cut,Tree.leaves,filter_union]
    have either : pare f l x + (if x = a then 0 else 1) = 0 ∨
        pare f u y + (if y = a then 0 else 1) = 0 := by omega
    rcases either with z|z
    · rw [join,cut_empty f full l a x z,empty_union]
      have := aux u y hu (by omega)
      simp only [Tree.edgeClades,List.cons_append,List.mem_cons,List.mem_append]
      tauto
    · rw [join,cut_empty f full u a y z,union_empty]
      have := aux l x hl (by omega)
      simp only [Tree.edgeClades,List.cons_append,List.mem_cons,List.mem_append]
      tauto

private lemma edge_one (t : Tree n) (nd : t.leaves.Nodup) (C : Finset (Fin n))
    (hc : C ∈ t.edgeClades) (a b : Fin r)
    (hf : ∀ i, f i = some (if i ∈ C then a else b)) : pare f t b ≤ 1 := by
  have out (t : Tree n) (miss : ∀ i ∈ t.leaves, i ∉ C) : pare f t b = 0 :=
    neutral_pare f t b (fun i hi => .inr (by rw [hf,ite_eq_right (miss i hi)]))
  have inside (t : Tree n) (eq : C = t.leaves.toFinset) : pare f t a = 0 :=
    neutral_pare f t a (fun i hi => .inr (by rw [hf,eq,ite_eq_left (List.mem_toFinset.mpr hi)]))
  induction t with
  | leaf => simp [Tree.edgeClades] at hc
  | fork l u hl hu =>
    obtain ⟨dl,du,d⟩ := List.nodup_append'.mp nd
    have right (sub : C ⊆ l.leaves.toFinset) : pare f u b = 0 :=
      out u (fun _ hi hc => List.disjoint_left.mp d (List.mem_toFinset.mp (sub hc)) hi)
    have left (sub : C ⊆ u.leaves.toFinset) : pare f l b = 0 :=
      out l (fun _ hi hc => List.disjoint_left.mp d hi (List.mem_toFinset.mp (sub hc)))
    simp only [Tree.edgeClades,List.cons_append,List.mem_cons,List.mem_append] at hc
    rcases hc with x|x|x|x
    · apply (fork_le f l u b a b).trans
      rw [inside l x,right x.subset]
      split_ifs <;> omega
    · apply (fork_le f l u b b a).trans
      rw [inside u x,left x.subset]
      split_ifs <;> omega
    · apply (fork_le f l u b b b).trans
      have := hl dl x
      simp [right (edge_inside _ _ x).2,this]
    · apply (fork_le f l u b b b).trans
      have := hu du x
      simp [left (edge_inside _ _ x).2,this]

lemma binary_display (t : Tree n) (ht : t.valid) (C : Finset (Fin n))
    (a b : Fin r) (hf : ∀ i, f i = some (if i ∈ C then a else b)) (hit : displays t C) :
    siteParsimony t f ≤ 1 := by
  rcases hit with h|h
  · exact (site_le f t b).trans (edge_one f t ht.1 C h a b hf)
  · apply (site_le f t a).trans (edge_one f t ht.1 _ h b a ?_)
    intro i
    by_cases hi : i ∈ C <;> simp [hf,hi]
end

theorem binary_miss {n r : ℕ} (f : Column n r) (t : Tree n) (ht : t.valid) (hn : 2 ≤ n)
    (C : Finset (Fin n)) (full : C.Nonempty) (proper : ∃ i, i ∉ C)
    (a b : Fin r) (diff : a ≠ b) (hf : ∀ i, f i = some (if i ∈ C then a else b))
    (miss : ¬ displays t C) : 2 ≤ siteParsimony t f := by
  by_contra! low
  obtain ⟨x,hx⟩ := site_eq f t a
  have cover : t.leaves.toFinset = univ := by ext i; simp [ht.2 i]
  have cut' := cost_one f (fun i => by simp [hf]) hn t x (by omega)
  by_cases ha : x = a
  · have eq : cut f t x = univ \ C := by
      ext i
      by_cases hi : i ∈ C <;> simp [cut,cover,hi,hf,ha,diff.symm]
    rw [eq] at cut'
    obtain ⟨j,hj⟩ := proper
    exact miss (.inr (cut'.resolve_left (ne_empty_iff_nonempty.mpr ⟨j,by simp [hj]⟩)))
  by_cases hb : x = b
  · have eq : cut f t x = C := by
      ext i
      by_cases hi : i ∈ C <;> simp [cut,cover,hi,hf,hb,diff]
    rw [eq] at cut'
    exact miss (.inl (cut'.resolve_left full.ne_empty))
  have eq : cut f t x = univ := by
    ext i
    by_cases hi : i ∈ C <;> simp [cut,cover,hi,hf,Ne.symm ha,Ne.symm hb]
  rw [eq] at cut'
  have h := cut'.resolve_left (ne_empty_iff_nonempty.mpr (full.mono (subset_univ _)))
  obtain ⟨j,_,abs⟩ := edge_proper t ht.1 univ h
  exact abs (mem_univ j)

end AlignmentScoresProof
