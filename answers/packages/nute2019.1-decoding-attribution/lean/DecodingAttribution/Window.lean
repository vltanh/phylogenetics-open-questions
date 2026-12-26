module
public import DecodingAttribution.WindowDefs

@[expose] public noncomputable section

namespace DecodingAttribution

private lemma all_steps :
    ∀ e ∈ transitions (fun _ => 0) (windowDecode 25), ∃ A ∈ windowDraws 25,
      e ∈ transitions (fun _ => 0) A := by decide +kernel

theorem windowFrequency :
    ∀ A ∈ windowDraws 25, ∀ C ∈ A, C ≠ windowAnchor 25 →
      ((windowDraws 25).filter fun D => decide (C ∈ D)).length =
        if C.card = 1 then 2 else 1 := by decide +kernel

theorem windowScore :
    weightedScore (windowDraws 25) (windowDecode 25) = 98 := by decide +kernel

private lemma windowHeads :
    ∀ A ∈ windowDraws 25, A.head? = some (windowAnchor 25) ∧
      windowAnchor 25 ∉ A.tail := by decide +kernel

theorem windowAnchored :
    ∀ A ∈ windowDraws 25, ∃ T, A = windowAnchor 25 :: T ∧ windowAnchor 25 ∉ T := by
  intro A h
  obtain ⟨h1,h2⟩ := windowHeads A h
  cases A with
  | nil => contradiction
  | cons c t =>
    obtain rfl := Option.some.inj h1
    exact ⟨t,rfl,h2⟩

private lemma keepRows (L : Alignment 25) :
    L.flatMap (fun C => C.toList.map Prod.snd) =
      (L.filter fun C => decide C.Nonempty).flatMap (fun C => C.toList.map Prod.snd) := by
  induction L with
  | nil => rfl
  | cons C L ih =>
    by_cases h : C.Nonempty
    · simp only [List.flatMap_cons, List.filter_cons, decide_eq_true h, ↓reduceIte, ih]
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp h
      simpa using ih

private lemma validRows (A : Alignment 25)
    (good : ∀ C ∈ A, C.Nonempty ∧ ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 → p = q)
    (traces : ∀ i : Fin 25,
      ((A.map fun C => C.filter fun p => p.1 = i).filter fun C => decide C.Nonempty) =
        (List.range (windowLengths 25 i)).map fun j => ({(i,j)} : Column 25)) :
    Valid (windowLengths 25) A := by
  refine ⟨good, fun i => ?_⟩
  have e := keepRows (A.map fun C => C.filter fun p => p.1 = i)
  rw [traces i] at e
  simpa [rowTrace, List.flatMap_map] using e

theorem windowValid :
    ∀ A ∈ windowDecode 25 :: windowDraws 25, Valid (windowLengths 25) A := by
  have good : ∀ A ∈ windowDecode 25 :: windowDraws 25,
      ∀ C ∈ A, C.Nonempty ∧ ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 → p = q := by decide +kernel
  have traces : ∀ A ∈ windowDecode 25 :: windowDraws 25, ∀ i : Fin 25,
      ((A.map fun C => C.filter fun p => p.1 = i).filter fun C => decide C.Nonempty) =
        (List.range (windowLengths 25 i)).map fun j => ({(i,j)} : Column 25) := by decide +kernel
  exact fun A h => validRows A (good A h) (traces A h)

theorem windowFeasible :
    Feasible (windowLengths 25) (windowDraws 25) (windowDecode 25) := by
  exact ⟨windowValid _ List.mem_cons_self, all_steps⟩

private lemma columnSize (C : Column 25)
    (h : ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 → p = q) :
    (columnPairs C).card = C.card.choose 2 := by
  let u := (C ×ˢ C).filter (fun p => p.1.1 < p.2.1)
  let v := (C ×ˢ C).filter (fun p => p.2.1 < p.1.1)
  have hd : Disjoint u v := by
    simp only [Finset.disjoint_left,u,v,Finset.mem_filter]
    exact fun _ p q => (not_lt_of_ge p.2.le) q.2
  have hu : u ∪ v = C.offDiag := by
    ext ⟨a,b⟩
    simp only [u,v,Finset.mem_union,Finset.mem_filter,Finset.mem_product,Finset.mem_offDiag]
    grind
  have he : u.card = v.card := by
    apply Finset.card_equiv (Equiv.prodComm _ _)
    simp [u,v,and_comm]
  have hc := Finset.card_union_of_disjoint hd
  rw [hu, Finset.offDiag_card, ← he, ← Nat.mul_sub_one] at hc
  change u.card = _
  rw [Nat.choose_two_right]
  omega

private lemma firstInPair (A : Alignment 25) (e : Homology 25) (he : e ∈ pairs A) :
    ∃ C ∈ A, e.1 ∈ C := by
  induction A with
  | nil => simp [pairs] at he
  | cons C A ih =>
    rcases Finset.mem_union.mp he with h | h
    · exact ⟨C,List.mem_cons_self,(Finset.mem_product.mp (Finset.mem_filter.mp h).1).1⟩
    · obtain ⟨D,hD,h⟩ := ih h
      exact ⟨D,List.mem_cons_of_mem _ hD,h⟩

private lemma pairsSize (A : Alignment 25) (disj : A.Pairwise Disjoint)
    (h : ∀ C ∈ A, C.Nonempty ∧ ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 → p = q) :
    (pairs A).card = (A.map fun C => C.card.choose 2).sum := by
  induction A with
  | nil => simp [pairs]
  | cons C A ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp disj
    have hd : Disjoint (columnPairs C) (pairs A) := by
      apply Finset.disjoint_left.mpr
      intro e hc ha
      obtain ⟨D,hD,hp⟩ := firstInPair A e ha
      exact Finset.disjoint_left.mp (head D hD)
        (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).1 hp
    rw [pairs, Finset.card_union_of_disjoint hd, columnSize C (h C List.mem_cons_self).2,
      ih tail (fun D hD => h D (List.mem_cons_of_mem _ hD)), List.map_cons, List.sum_cons]

theorem windowMetrics :
    (pairs [windowAnchor 25]).card = 1 ∧
      ∀ A ∈ windowDraws 25, pairs [windowAnchor 25] ⊆ pairs A ∧
        122 ≤ (pairs A).card ∧ A.length ≤ 5 := by
  have obs : ∀ A ∈ windowDraws 25, A.Pairwise Disjoint ∧
      122 ≤ (A.map fun C => C.card.choose 2).sum ∧ A.length ≤ 5 := by decide +kernel
  refine ⟨by decide +kernel, ?_⟩
  intro A h
  obtain ⟨hd,hk,hl⟩ := obs A h
  rw [pairsSize A hd (windowValid A (List.mem_cons_of_mem _ h)).1]
  refine ⟨?_,hk,hl⟩
  obtain ⟨T,rfl,_⟩ := windowAnchored A h
  simp [pairs]

theorem windowDecodeStats :
    (windowDraws 25).length = 24 ∧ (windowDecode 25).length = 26 ∧
      pairs (windowDecode 25) = pairs [windowAnchor 25] := by
  decide +kernel

theorem windowEffect :
    ∀ R ∈ windowDraws 25, 26/5 ≤ expansion (windowDecode 25) R ∧
      precision (windowDecode 25) R = 1 ∧ «recall» (windowDecode 25) R ≤ 1/122 := by
  intro R hR
  obtain ⟨_,hd,hp⟩ := windowDecodeStats
  obtain ⟨hs,hk,hl⟩ := windowMetrics.2 R hR
  have hl0 : 0 < R.length := by
    obtain ⟨T,rfl,_⟩ := windowAnchored R hR
    simp
  have hk0 : 0 < (pairs R).card := by omega
  rw [expansion, precision, «recall», hd, hp, Finset.inter_eq_left.mpr hs, windowMetrics.1]
  push_cast
  exact ⟨div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hl0) (by exact_mod_cast hl),
    div_one _, div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hk)⟩

end DecodingAttribution
