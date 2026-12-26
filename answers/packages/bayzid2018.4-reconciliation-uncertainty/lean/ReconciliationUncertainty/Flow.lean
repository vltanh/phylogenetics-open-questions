module

public import ReconciliationUncertainty.Defs

@[expose] public noncomputable section

namespace ReconciliationUncertainty

open ReconciliationUncertainty.Tree Finset

section

variable {α : Type} [DecidableEq α]

private lemma supp_join (a b : Tree α) : support (node a b) = support a ∪ support b := by
  simp [support, leaves]

private lemma supp_ne (t : Tree α) : (support t).Nonempty := by
  induction t with
  | leaf x => simp [support, leaves]
  | node a b ih _ => rw [supp_join]; exact ih.mono subset_union_left

private lemma separate (a b : Tree α) (h : (leaves (node a b)).Nodup) :
    (leaves a).Nodup ∧ (leaves b).Nodup ∧ Disjoint (support a) (support b) := by
  simpa [leaves, support, List.nodup_append, disjoint_iff_ne] using h

private lemma clades_join (a b : Tree α) (C : Finset α) :
    C ∈ clades (node a b) ↔ C ∈ clades a ∨ C ∈ clades b ∨ C = support a ∪ support b := by
  simp only [clades, localSplits, leaves, List.map_append, List.map_cons, List.mem_append,
    List.mem_cons]
  tauto

private lemma clades_bound {t : Tree α} {C : Finset α} (h : C ∈ clades t) :
    C ⊆ support t := by
  induction t with
  | leaf x => exact (show C = support (leaf x) by simpa [clades, localSplits, leaves, support] using h).subset
  | node a b ha hb =>
    rw [supp_join]
    rcases (clades_join a b C).mp h with l | r | e
    · exact (ha l).trans subset_union_left
    · exact (hb r).trans subset_union_right
    · exact e.subset

private lemma root_mem (t : Tree α) : support t ∈ clades t := by
  cases t with
  | leaf x => simp [support, clades, leaves, localSplits]
  | node a b => exact (clades_join _ _ _).mpr (.inr (.inr (supp_join _ _)))

private lemma proper_side {A B : Finset α} (h : Disjoint A B) (ne : B.Nonempty) :
    A ⊂ A ∪ B := by
  obtain ⟨x, hx⟩ := ne
  exact (ssubset_iff_of_subset subset_union_left).mpr
    ⟨x, mem_union_right _ hx, disjoint_left.mp h.symm hx⟩

private def present (C : Finset α) (t : Tree α) : ℝ := if C ∈ clades t then 1 else 0

private lemma present_join (C : Finset α) (hC : C.Nonempty) (a b : Tree α)
    (sep : Disjoint (support a) (support b)) :
    present C (node a b) = present C a + present C b +
      if C = support a ∪ support b then 1 else 0 := by
  have h₁ := proper_side sep (supp_ne b)
  have h₂ := proper_side sep.symm (supp_ne a)
  rw [union_comm] at h₂
  have h₃ (l : C ∈ clades a) (r : C ∈ clades b) : False := by
    obtain ⟨x, hx⟩ := hC
    exact disjoint_left.mp sep (clades_bound l hx) (clades_bound r hx)
  have h₄ (l : C ∈ clades a) (e : C = support a ∪ support b) : False :=
    h₁.2 (e ▸ clades_bound l)
  have h₅ (r : C ∈ clades b) (e : C = support a ∪ support b) : False :=
    h₂.2 (e ▸ clades_bound r)
  unfold present
  simp only [clades_join]
  split_ifs <;> norm_num <;> grind

private def hits (A B : Finset α) (t : Tree α) : ℝ :=
  ((localSplits t).filter (fun p => decide (unorderedMatch A B p))).length

private def hit (A B U V : Finset α) : ℝ :=
  if unorderedMatch A B (U, V) then 1 else 0

private lemma hits_join (A B : Finset α) (a b : Tree α) :
    hits A B (node a b) = hits A B a + hits A B b + hit A B (support a) (support b) := by
  simp only [hits, hit, localSplits, List.cons_append, List.filter_cons, decide_eq_true_eq,
    List.filter_append]
  split <;> simp

private lemma match_union {A B U V : Finset α} (h : unorderedMatch A B (U, V)) :
    U ∪ V = A ∪ B := by
  rcases h with h | h
  · exact congrArg (fun p : Finset α × Finset α => p.1 ∪ p.2) h
  · exact (congrArg (fun p : Finset α × Finset α => p.1 ∪ p.2) h).trans (union_comm _ _)

variable [Fintype α]

private lemma incoming_node (U V : Finset α) (sep : Disjoint U V)
    (u : U.Nonempty) (v : V.Nonempty) (C : Finset α) :
    (∑ D ∈ univ.filter (C ⊂ ·), hit C (D \ C) U V) =
      (if C = U then 1 else 0) + (if C = V then 1 else 0) := by
  have ne : U ≠ V := by
    obtain ⟨x, hx⟩ := u
    exact fun e => disjoint_left.mp sep hx (e ▸ hx)
  rw [sum_filter, sum_eq_single (U ∪ V)]
  · by_cases ml : C = U
    · subst C
      simp [hit, unorderedMatch, union_sdiff_cancel_left sep, ne, proper_side sep v]
    by_cases mr : C = V
    · subst C
      rw [union_comm]
      simp [hit, unorderedMatch, union_sdiff_cancel_left sep.symm, ne.symm, proper_side sep.symm u]
    simp [hit, unorderedMatch, ml, mr, Ne.symm ml, Ne.symm mr]
  · intro D _ hn
    split
    · rename_i hD
      rw [hit, ite_eq_right]
      exact fun e => hn ((match_union e).trans (union_sdiff_of_subset hD.1)).symm
    · rfl
  · simp

private lemma incoming_tree (C : Finset α) (hC : C.Nonempty)
    (t : Tree α) (nd : (leaves t).Nodup) :
    (∑ D ∈ univ.filter (C ⊂ ·), hits C (D \ C) t) +
      (if C = support t then 1 else 0) = present C t := by
  induction t with
  | leaf x => simp [present, hits, support, clades, localSplits, leaves]
  | node a b ha hb =>
    obtain ⟨a₀, b₀, sep⟩ := separate a b nd
    simp only [hits_join, sum_add_distrib, incoming_node _ _ sep (supp_ne a) (supp_ne b),
      present_join C hC a b sep, supp_join, ← ha a₀, ← hb b₀]
    ring

private lemma outgoing_node (U V : Finset α) (sep : Disjoint U V)
    (u : U.Nonempty) (v : V.Nonempty) (C : Finset α) (x : α) (hx : x ∈ C) :
    (∑ A ∈ univ.filter (fun A => A ⊂ C ∧ x ∈ A), hit A (C \ A) U V) =
      if C = U ∪ V then 1 else 0 := by
  by_cases eq : C = U ∪ V
  · subst C
    rw [ite_eq_left rfl]
    rcases mem_union.mp hx with h | h
    · have h' := disjoint_left.mp sep h
      rw [sum_eq_single U]
      · simp [hit, unorderedMatch, union_sdiff_cancel_left sep]
      · intro A hA ne
        have ha := (mem_filter.mp hA).2.2
        rw [hit, ite_eq_right]
        rintro (e | e)
        · exact ne (Prod.mk.inj e).1.symm
        · exact h' ((Prod.mk.inj e).2.symm ▸ ha)
      · exact fun e => False.elim (e (mem_filter.mpr ⟨mem_univ _, proper_side sep v, h⟩))
    · have h' := disjoint_left.mp sep.symm h
      rw [sum_eq_single V]
      · simp [hit, unorderedMatch, union_sdiff_cancel_right sep]
      · intro A hA ne
        have ha := (mem_filter.mp hA).2.2
        rw [hit, ite_eq_right]
        rintro (e | e)
        · exact h' ((Prod.mk.inj e).1.symm ▸ ha)
        · exact ne (Prod.mk.inj e).2.symm
      · rw [union_comm]
        exact fun e => False.elim (e (mem_filter.mpr ⟨mem_univ _, proper_side sep.symm u, h⟩))
  rw [ite_eq_right eq]
  refine sum_eq_zero fun A hA => ?_
  have sub := (mem_filter.mp hA).2.1.1
  rw [hit, ite_eq_right]
  exact fun e => eq ((match_union e).trans (union_sdiff_of_subset sub)).symm

private lemma outgoing_tree (C : Finset α) (large : 1 < C.card) (x : α) (hx : x ∈ C)
    (t : Tree α) (nd : (leaves t).Nodup) :
    (∑ A ∈ univ.filter (fun A => A ⊂ C ∧ x ∈ A), hits A (C \ A) t) = present C t := by
  induction t with
  | leaf y =>
    have ne : C ≠ {y} := by rintro rfl; simp at large
    simp [present, hits, clades, localSplits, leaves, ne]
  | node a b ha hb =>
    obtain ⟨a₀, b₀, sep⟩ := separate a b nd
    simp only [hits_join, sum_add_distrib, outgoing_node _ _ sep (supp_ne a) (supp_ne b) C x hx,
      present_join C ⟨x, hx⟩ a b sep, ha a₀, hb b₀]

end

section

variable {α : Type} [DecidableEq α]

private lemma sum_hits_avg {ι : Type} (s : Finset ι) (f g : ι → Finset α)
    (P : Law α) (C : Finset α)
    (ok : ∀ p ∈ P, (∑ i ∈ s, hits (f i) (g i) p.2) = present C p.2) :
    (∑ i ∈ s, splitMass P (f i) (g i)) = cladeMass P C := by
  induction P with
  | nil => simp [splitMass, cladeMass, avg]
  | cons p P ih =>
    have h := ok p (List.mem_cons_self ..)
    have ht := ih fun q hq => ok q (List.mem_cons_of_mem _ hq)
    change (∑ i ∈ s, (p.1 * hits (f i) (g i) p.2 + splitMass P (f i) (g i))) =
      p.1 * present C p.2 + cladeMass P C
    rw [sum_add_distrib, ← mul_sum, h, ht]

private lemma absent_zero (A B : Finset α) (t : Tree α) (absent : A ∪ B ∉ clades t) :
    hits A B t = 0 := by
  rw [hits, Nat.cast_eq_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro p hp ht
  apply absent
  unfold clades
  apply List.mem_append_right
  obtain ⟨U, V⟩ := p
  exact List.mem_map.mpr ⟨(U, V), hp, match_union (of_decide_eq_true ht)⟩

private lemma clade_nonneg (P : Law α) (C : Finset α) (nn : ∀ p ∈ P, 0 ≤ p.1) :
    0 ≤ cladeMass P C := by
  unfold cladeMass avg
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (nn p hp) (by dsimp only; split <;> norm_num)

private lemma split_zero (P : Law α) (A B : Finset α) (nn : ∀ p ∈ P, 0 ≤ p.1)
    (zero : cladeMass P (A ∪ B) = 0) : splitMass P A B = 0 := by
  induction P with
  | nil => simp [splitMass, avg]
  | cons p P ih =>
    have nn' := fun q (h : q ∈ P) => nn q (List.mem_cons_of_mem _ h)
    have h := clade_nonneg P (A ∪ B) nn'
    have w := nn p (List.mem_cons_self ..)
    change p.1 * present (A ∪ B) p.2 + cladeMass P (A ∪ B) = 0 at zero
    change p.1 * hits A B p.2 + splitMass P A B = 0
    by_cases hitP : A ∪ B ∈ clades p.2
    · simp [present, hitP] at zero
      rw [show p.1 = 0 by linarith, zero_mul, zero_add, ih nn' (by linarith)]
    · simp [present, hitP] at zero
      rw [absent_zero A B _ hitP, mul_zero, zero_add, ih nn' zero]

private lemma parent_factor (P : Law α) (A B : Finset α) (nn : ∀ p ∈ P, 0 ≤ p.1) :
    cladeMass P (A ∪ B) * branchProbability P A B = splitMass P A B := by
  unfold branchProbability
  by_cases h : cladeMass P (A ∪ B) = 0
  · rw [split_zero P A B nn h, zero_div, mul_zero]
  · field_simp

private lemma pair_valid (t : Tree α) (nd : (leaves t).Nodup) (p : Finset α × Finset α)
    (hp : p ∈ localSplits t) : p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2 := by
  induction t with
  | leaf x => simp [localSplits] at hp
  | node a b ha hb =>
    obtain ⟨da, db, sep⟩ := separate a b nd
    simp only [localSplits, List.mem_append, List.mem_cons] at hp
    rcases hp with (rfl | l) | r
    · exact ⟨supp_ne a, supp_ne b, sep⟩
    · exact ha da l
    · exact hb db r

private lemma invalid_zero (P : Law α) (nd : ∀ p ∈ P, (leaves p.2).Nodup)
    (A B : Finset α) (bad : ¬(A.Nonempty ∧ B.Nonempty ∧ Disjoint A B)) : splitMass P A B = 0 := by
  induction P with
  | nil => simp [splitMass, avg]
  | cons p P ih =>
    have hzero : hits A B p.2 = 0 := by
      rw [hits, Nat.cast_eq_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq eq
      have valid := pair_valid p.2 (nd p (List.mem_cons_self ..)) q hq
      have m : unorderedMatch A B q := of_decide_eq_true eq
      rcases m with rfl | rfl
      · exact bad valid
      · exact bad ⟨valid.2.1, valid.1, valid.2.2.symm⟩
    change p.1 * hits A B p.2 + splitMass P A B = 0
    rw [hzero, mul_zero, zero_add, ih fun q h => nd q (List.mem_cons_of_mem _ h)]

variable [Fintype α]

private lemma total_root (P : Law α) (norm : (P.map Prod.fst).sum = 1)
    (full : ∀ p ∈ P, (leaves p.2).Nodup ∧ support p.2 = univ) :
    cladeMass P univ = 1 := by
  rw [← norm]
  unfold cladeMass avg
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := root_mem p.2
  rw [(full p hp).2] at h
  simp [h]

private lemma incoming_mass (P : Law α) (C : Finset α) (hC : C.Nonempty) (ne : C ≠ univ)
    (full : ∀ p ∈ P, (leaves p.2).Nodup ∧ support p.2 = univ) :
    (∑ D ∈ univ.filter (C ⊂ ·), splitMass P C (D \ C)) = cladeMass P C := by
  refine sum_hits_avg _ (fun _ => C) (fun D => D \ C) P C ?_
  intro p hp
  obtain ⟨nd, eq⟩ := full p hp
  simpa [eq, ne] using incoming_tree C hC p.2 nd

private lemma flow_eq (P Q : Law α) (norm : (Q.map Prod.fst).sum = 1)
    (full : ∀ p ∈ Q, (leaves p.2).Nodup ∧ support p.2 = univ)
    (step : ∀ A B, cladeMass Q (A ∪ B) * branchProbability P A B = splitMass Q A B)
    (fuel : ℕ) (C : Finset α) (hC : C.Nonempty) (steps : Fintype.card α ≤ C.card + fuel) :
    cladeFlow P fuel C = cladeMass Q C := by
  induction fuel generalizing C with
  | zero =>
    have e := eq_univ_of_card C (by have := card_le_univ C; omega)
    rw [e, cladeFlow, ite_eq_left rfl, total_root Q norm full]
  | succ n ih =>
    rw [cladeFlow]
    split
    · rename_i e
      rw [e, total_root Q norm full]
    · rename_i ne
      rw [← sum_filter, ← incoming_mass Q C hC ne full]
      apply sum_congr rfl
      intro D hD
      have ss := (mem_filter.mp hD).2
      have lt := card_lt_card ss
      rw [ih D (hC.mono ss.1) (by omega)]
      simpa only [union_sdiff_of_subset ss.1] using step C (D \ C)

end

theorem conditional_marginals {α : Type} [Fintype α] [DecidableEq α] (P : Law α)
    (norm : (P.map Prod.fst).sum = 1)
    (nonneg : ∀ p ∈ P, 0 ≤ p.1)
    (full : ∀ p ∈ P, (leaves p.2).Nodup ∧ support p.2 = Finset.univ)
    (C : Finset α) (hC : C.Nonempty) :
    cladeFlow P (Fintype.card α) C = cladeMass P C := by
  exact flow_eq P P norm full (fun A B => parent_factor P A B nonneg) _ C hC (by omega)

theorem conditional_split_marginals {α : Type} [Fintype α] [DecidableEq α] (P : Law α)
    (norm : (P.map Prod.fst).sum = 1)
    (nonneg : ∀ p ∈ P, 0 ≤ p.1)
    (full : ∀ p ∈ P, (leaves p.2).Nodup ∧ support p.2 = Finset.univ)
    (A B : Finset α) (ne : (A ∪ B).Nonempty) :
    cladeFlow P (Fintype.card α) (A ∪ B) * branchProbability P A B = splitMass P A B := by
  rw [conditional_marginals P norm nonneg full _ ne, parent_factor P A B nonneg]

theorem conditional_nonnegative {α : Type} [DecidableEq α] (P : Law α)
    (nonneg : ∀ p ∈ P, 0 ≤ p.1) (A B : Finset α) :
    0 ≤ branchProbability P A B := by
  apply div_nonneg _ (clade_nonneg P (A ∪ B) nonneg)
  unfold splitMass avg
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (nonneg p hp) (Nat.cast_nonneg _)

theorem conditional_normalization {α : Type} [Fintype α] [DecidableEq α] (P : Law α)
    (nd : ∀ p ∈ P, (leaves p.2).Nodup)
    (C : Finset α) (large : 1 < C.card) (x : α) (hx : x ∈ C)
    (pos : 0 < cladeMass P C) :
    (∑ A ∈ Finset.univ.filter (fun A => A ⊂ C ∧ x ∈ A), branchProbability P A (C \ A)) = 1 := by
  have eq := sum_hits_avg (univ.filter (fun A => A ⊂ C ∧ x ∈ A)) id (fun A => C \ A) P C
    (fun p h => outgoing_tree C large x hx p.2 (nd p h))
  calc
    _ = (∑ A ∈ univ.filter (fun A => A ⊂ C ∧ x ∈ A), splitMass P A (C \ A)) / cladeMass P C := by
      rw [sum_div]
      apply sum_congr rfl
      intro A hA
      rw [branchProbability, union_sdiff_of_subset (mem_filter.mp hA).2.1.1]
    _ = 1 := by rw [show (∑ A ∈ univ.filter (fun A => A ⊂ C ∧ x ∈ A),
      splitMass P A (C \ A)) = cladeMass P C from eq, div_self pos.ne']

theorem conditional_law_marginals {α : Type} [Fintype α] [DecidableEq α] (P Q : Law α)
    (normP : (P.map Prod.fst).sum = 1) (normQ : (Q.map Prod.fst).sum = 1)
    (nnP : ∀ p ∈ P, 0 ≤ p.1) (nnQ : ∀ p ∈ Q, 0 ≤ p.1)
    (fullP : ∀ p ∈ P, (leaves p.2).Nodup ∧ support p.2 = Finset.univ)
    (fullQ : ∀ p ∈ Q, (leaves p.2).Nodup ∧ support p.2 = Finset.univ)
    (rule : ∀ A B : Finset α, A.Nonempty → B.Nonempty → Disjoint A B →
      0 < cladeMass Q (A ∪ B) → branchProbability Q A B = branchProbability P A B) :
    (∀ C : Finset α, C.Nonempty → cladeMass Q C = cladeMass P C) ∧
    (∀ A B, splitMass Q A B = splitMass P A B) := by
  have step (A B : Finset α) :
      cladeMass Q (A ∪ B) * branchProbability P A B = splitMass Q A B := by
    by_cases valid : A.Nonempty ∧ B.Nonempty ∧ Disjoint A B
    · rcases (clade_nonneg Q (A ∪ B) nnQ).eq_or_lt with zero | pos
      · rw [split_zero Q A B nnQ zero.symm, ← zero, zero_mul]
      · rw [← rule A B valid.1 valid.2.1 valid.2.2 pos, parent_factor Q A B nnQ]
    · rw [branchProbability, invalid_zero P (fun p h => (fullP p h).1) A B valid,
        invalid_zero Q (fun p h => (fullQ p h).1) A B valid, zero_div, mul_zero]
  have same (C : Finset α) (ne : C.Nonempty) : cladeMass Q C = cladeMass P C :=
    (flow_eq P Q normQ fullQ step (Fintype.card α) C ne (by omega)).symm.trans
      (conditional_marginals P normP nnP fullP C ne)
  refine ⟨same, fun A B => ?_⟩
  by_cases ha : A.Nonempty
  · rw [← step A B, same (A ∪ B) (ha.mono subset_union_left), parent_factor P A B nnP]
  · have bad : ¬(A.Nonempty ∧ B.Nonempty ∧ Disjoint A B) := fun h => ha h.1
    rw [invalid_zero P (fun p h => (fullP p h).1) A B bad,
      invalid_zero Q (fun p h => (fullQ p h).1) A B bad]

end ReconciliationUncertainty
