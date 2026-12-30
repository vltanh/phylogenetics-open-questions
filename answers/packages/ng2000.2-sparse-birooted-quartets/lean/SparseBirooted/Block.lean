module

public import SparseBirooted.DenseDefs
public import SparseBirooted.Threshold

@[expose] public section

namespace SparseBirooted

variable {α : Type}

/-- `lem:block` Each block contains one record per unordered ordinary pair. -/
theorem block_length (x z : α) (O : List α) : (block x z O).length = O.length.choose 2 := by
  induction O with
  | nil => rfl
  | cons a as ih =>
    rw [block, List.length_append, List.length_map, ih, List.length_cons,
      Nat.choose_succ_succ _ 1, Nat.choose_one_right]

/-- `lem:block` Block records contain the prescribed pair and distinct listed partners. -/
theorem block_member (x z : α) (O : List α) (hn : O.Nodup)
    (q : Quartet α) (hq : q ∈ block x z O) :
    q.a = x ∧ q.b = z ∧ q.c ∈ O ∧ q.d ∈ O ∧ q.c ≠ q.d := by
  induction O with
  | nil => simp [block] at hq
  | cons a as ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp hn
    rcases List.mem_append.mp hq with h|h
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      exact ⟨rfl,rfl,List.mem_cons_self,List.mem_cons_of_mem _ hb,Ne.symm (ne_of_mem_of_not_mem hb ha)⟩
    · obtain ⟨e,f,hc,hd,hne⟩ := ih hs h
      exact ⟨e,f,List.mem_cons_of_mem _ hc,List.mem_cons_of_mem _ hd,hne⟩

/-- `lem:block` Each block has distinct records. -/
theorem block_nodup (x z : α) (O : List α) (hn : O.Nodup) : (block x z O).Nodup := by
  induction O with
  | nil => simp [block]
  | cons a as ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp hn
    rw [block,List.nodup_append]
    refine ⟨List.Nodup.map (fun _ _ he => congrArg Quartet.d he) hs,ih hs,?_⟩
    intro q hq r hr e
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hq
    subst r
    exact ha (block_member x z as hs _ hr).2.2.1

/-- `lem:block` Every pair of distinct prior ordinary labels occurs in the block. -/
theorem block_pair (x z : α) (O : List α) (v w : α) (hv : v ∈ O) (hw : w ∈ O)
    (hne : v ≠ w) : ∃ q ∈ block x z O, q.Uses v ∧ q.Uses w := by
  induction O with
  | nil => contradiction
  | cons a as ih =>
    rw [block]
    rcases List.mem_cons.mp hv with rfl|hvt
    · have hb := (List.mem_cons.mp hw).resolve_left hne.symm
      exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hb),
        .inr (.inr (.inl rfl)),.inr (.inr (.inr rfl))⟩
    rcases List.mem_cons.mp hw with rfl|hw
    · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hvt),
        .inr (.inr (.inr rfl)),.inr (.inr (.inl rfl))⟩
    obtain ⟨q,hq,u⟩ := ih hvt hw
    exact ⟨q,List.mem_append_right _ hq,u⟩

variable [DecidableEq α]

theorem ordinary_mem (L : List α) (x y v : α) :
    v ∈ ordinary L x y ↔ v ∈ L ∧ v ≠ x ∧ v ≠ y := by
  simp [ordinary]

/-- `lem:block` Removing the distinct references leaves the ordinary labels. -/
theorem ordinary_size (L : List α) (x y : α) (hn : L.Nodup) (hx : x ∈ L) (hy : y ∈ L)
    (hne : x ≠ y) : (ordinary L x y).length + 2 = L.length := by
  have hh (R : List α) (h : R.Nodup) : (ordinary R x y).length +
      (if x ∈ R then 1 else 0) + (if y ∈ R then 1 else 0) = R.length := by
    induction R with
    | nil => simp [ordinary]
    | cons a as ih =>
      obtain ⟨ha,hs⟩ := List.nodup_cons.mp h
      specialize ih hs
      unfold ordinary at ih ⊢
      by_cases hax : a = x
      · subst a; simp [hne, hne.symm, ha] at ih ⊢; omega
      by_cases hay : a = y
      · subst a; simp [hne, ha] at ih ⊢; omega
      simp [hax,hay, Ne.symm hax, Ne.symm hay] at ih ⊢
      omega
  simpa [hx,hy,Nat.add_assoc] using hh L hn

/-- `lem:block` Each prior ordinary label occurs with every other one. -/
theorem block_hits (x z : α) (O : List α) (hn : O.Nodup) (v : α)
    (hv : v ∈ O) (hx : v ≠ x) (hz : v ≠ z) :
    occurrences v (block x z O) + 1 = O.length := by
  induction O with
  | nil => contradiction
  | cons a as ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp hn
    rw [block,occurrences,List.countP_append,List.length_cons]
    rcases List.mem_cons.mp hv with he|hh
    · subst a
      have hzero : occurrences v (block x z as) = 0 := by
        apply List.countP_eq_zero.mpr
        intro q hq ht
        obtain ⟨e,f,c,d,_⟩ := block_member x z as hs q hq
        have hh := of_decide_eq_true ht
        simp only [Quartet.Uses,e,f,hx,hz,false_or] at hh
        rcases hh with u|u
        · exact ha (u.symm ▸ c)
        · exact ha (u.symm ▸ d)
      unfold occurrences at hzero
      rw [hzero]
      simp [List.countP_map,Function.comp_def, Quartet.Uses]
    · have hne : v ≠ a := ne_of_mem_of_not_mem hh ha
      have hhead : (as.map (fun b => Quartet.mk x z a b)).countP (fun q => decide (q.Uses v)) = 1 := by
        rw [List.countP_map]
        have he : (fun q : Quartet α => decide (q.Uses v)) ∘ (fun b => Quartet.mk x z a b) =
            (fun b => b == v) := by
          funext b
          by_cases h : b = v <;> simp [Quartet.Uses, hx,hz,hne,h,Ne.symm]
        rw [he, ← List.count_eq_countP]
        exact List.count_eq_one_of_mem hs hh
      have ht := ih hs hh
      unfold occurrences at ht
      rw [hhead]
      omega

end SparseBirooted
