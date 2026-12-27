module

public import BlockGibbs.Core

@[expose] public section

open Classical

namespace BlockGibbs

private theorem singleton_of_card_one {r : ℕ} (c : Support r) (h : Fin r)
    (hm : h ∈ c) (hs : c.card = 1) : c = {h} := by
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hs
  simp at hm
  simp [hm]

private theorem inflate_moves_on_support {r : ℕ} (h : Fin r) (a : Alignment r)
    (valid : ∀ c ∈ a, c.Nonempty) : inflate h (moves h a) (complement h a) = some a := by
  induction a with
  | nil => rfl
  | cons c rest ih =>
    have hn := valid c (List.mem_cons_self ..)
    have hr := ih (fun d hd => valid d (List.mem_cons_of_mem _ hd))
    by_cases hm : h ∈ c
    · by_cases hc : c.card = 1
      · rw [singleton_of_card_one c h hm hc]
        simp [moves, complement, inflate] at hr ⊢
        exact hr
      · have he : (c.erase h).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hm]
          have hpos := Finset.card_pos.mpr hn
          omega
        have hc' : ¬c.card = 1 := hc
        change inflate h (moves h (c :: rest)) (complement h (c :: rest)) = _
        simp [moves, complement, hm, hc', he, inflate, Finset.insert_erase hm] at hr ⊢
        exact hr
    · have he : c.erase h = c := Finset.erase_eq_of_notMem hm
      simp [moves, complement, hm, hn, he, inflate] at hr ⊢
      exact hr

theorem inflate_moves {r : ℕ} (n : Fin r → ℕ) (h : Fin r)
    (a : Alignment r) (ha : legal n a) :
    inflate h (moves h a) (complement h a) = some a := by
  exact inflate_moves_on_support h a ha.1

private theorem support_of_complement {r : ℕ} (h : Fin r) (a : Alignment r) :
    ∀ c ∈ complement h a, h ∉ c ∧ c.Nonempty := by
  intro c hc
  rw [complement, List.mem_filter] at hc
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc.1
  exact ⟨Finset.notMem_erase _ _, of_decide_eq_true hc.2⟩

private theorem moves_after_inflate {r : ℕ} (h : Fin r)
    (p : List Move) (b a : Alignment r) (result : inflate h p b = some a)
    (wellformed : ∀ c ∈ b, h ∉ c ∧ c.Nonempty) : moves h a = p := by
  induction p generalizing a b with
  | nil =>
    cases b with
    | nil => simpa [inflate, moves] using congrArg (Option.map (moves h)) result.symm
    | cons => simp [inflate] at result
  | cons u tail ih =>
    cases u with
    | row =>
      simp only [inflate, Option.map_eq_some_iff] at result
      obtain ⟨rest, hr, rfl⟩ := result
      simpa [moves] using ih b rest hr wellformed
    | profile =>
      cases b with
      | nil => simp [inflate] at result
      | cons c cs =>
        have hno := (wellformed c (List.mem_cons_self ..)).1
        simp only [inflate, Option.map_eq_some_iff] at result
        obtain ⟨rest, hr, rfl⟩ := result
        simpa [moves, hno] using ih cs rest hr (fun d hd => wellformed d (List.mem_cons_of_mem _ hd))
    | joint =>
      cases b with
      | nil => simp [inflate] at result
      | cons c cs =>
        have ⟨hno, hn⟩ := wellformed c (List.mem_cons_self ..)
        have hc : (insert h c).card ≠ 1 := by
          rw [Finset.card_insert_of_notMem hno]
          have hp := Finset.card_pos.mpr hn
          omega
        simp only [inflate, Option.map_eq_some_iff] at result
        obtain ⟨rest, hr, rfl⟩ := result
        simpa [moves, hc] using ih cs rest hr (fun d hd => wellformed d (List.mem_cons_of_mem _ hd))

theorem paths_bijective {r : ℕ} (n : Fin r → ℕ) (h : Fin r) (b : Alignment r)
    (p : List Move) (hp : admissiblePath n h b p) :
    ∃! a : Alignment r, legal n a ∧ complement h a = b ∧ moves h a = p := by
  obtain ⟨a, hi, hl, hc⟩ := hp
  have hn := support_of_complement h a
  rw [hc] at hn
  refine ⟨a, ⟨hl, hc, moves_after_inflate h p b a hi hn⟩, ?_⟩
  intro c ⟨hcl, hcc, hcm⟩
  have ht := inflate_moves n h c hcl
  rw [hcc, hcm, hi] at ht
  exact (Option.some.inj ht).symm

private theorem count_in_complement {r : ℕ} (a : Alignment r) (h i : Fin r)
    (hne : i ≠ h) : rowLength (complement h a) i = rowLength a i := by
  induction a with
  | nil => rfl
  | cons c tail ih =>
    by_cases hi : i ∈ c
    · have herase : i ∈ c.erase h := Finset.mem_erase.mpr ⟨hne, hi⟩
      have hn : (c.erase h).Nonempty := ⟨i, herase⟩
      simp [rowLength, complement, hi, hn, herase] at ih ⊢
      exact ih
    · have herase : i ∉ c.erase h := fun h => hi (Finset.mem_of_mem_erase h)
      by_cases hn : (c.erase h).Nonempty <;>
        simpa [rowLength, complement, hi, herase, hn] using ih

private theorem two_row_unique_column (h i : Fin 2) (hne : i ≠ h) (c : Support 2)
    (hn : c.Nonempty) (hm : h ∉ c) : c = {i} := by
  have covers (j : Fin 2) : j = h ∨ j = i := by
    fin_cases h <;> fin_cases i <;> fin_cases j <;> simp_all
  ext j
  rcases covers j with rfl | rfl
  · simp [hm, Ne.symm hne]
  · obtain ⟨j, hj⟩ := hn
    rcases covers j with rfl | rfl
    · exact (hm hj).elim
    · simp [hj]

private theorem repeat_pair_complement (a : Alignment 2) (h i : Fin 2) (hne : i ≠ h) :
    complement h a = List.replicate (rowLength a i) {i} := by
  have step (b : Alignment 2) (hb : ∀ c ∈ b, c = {i}) :
      b = List.replicate (rowLength b i) {i} := by
    induction b with
    | nil => rfl
    | cons c rest ih =>
      have hc := hb c (List.mem_cons_self ..)
      have hr := ih (fun d hd => hb d (List.mem_cons_of_mem _ hd))
      rw [hc]
      simpa [rowLength, List.replicate_succ] using congrArg (List.cons ({i} : Support 2)) hr
  rw [← count_in_complement a h i hne]
  apply step
  intro c hc
  obtain ⟨hm, hn⟩ := support_of_complement h a c hc
  exact two_row_unique_column h i hne c hn hm

theorem pair_complement_fixed {α : Type} (obs : Fin 2 → List α) (h : Fin 2)
    (a b : Alignment 2) (ha : legal (fun i => (obs i).length) a)
    (hb : legal (fun i => (obs i).length) b) : complement h a = complement h b := by
  have hn : h.rev ≠ h := by fin_cases h <;> decide
  rw [repeat_pair_complement a h h.rev hn, repeat_pair_complement b h h.rev hn,
    ha.2.1 h.rev, hb.2.1 h.rev]

end BlockGibbs
