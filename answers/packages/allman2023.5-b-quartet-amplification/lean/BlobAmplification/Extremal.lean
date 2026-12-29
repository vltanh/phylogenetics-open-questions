module

public import BlobAmplification.Basis

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset

variable {T : Table α} {U X : Finset α} {a c : α}

/-- `thm:min` The optimal extension can keep any prescribed pair of anchors. -/
theorem anchored_extension (hT : Matching U T) (hX : X ⊆ U) (hx : 3 ≤ X.card)
    (ha : a ∈ X) (hc : c ∈ X) (hac : a ≠ c) :
    ∃ s ⊆ quartets U \ quartets X, s.card = U.card - X.card ∧
      (∀ q ∈ s, a ∈ q ∧ c ∈ q) ∧ closure U T (quartets X ∪ s) = quartets U := by
  have hd : ¬X ⊆ ({a,c} : Finset α) := by
    intro h
    have := card_le_card h
    simp [hac] at this
    omega
  obtain ⟨d,hd,hout⟩ := not_subset.mp hd
  simp only [mem_insert,mem_singleton,not_or] at hout
  let D : Finset α := {a,c,d}
  let old := (X \ D).toList
  let todo := (U \ X).toList
  have hbase : baseSet a c d old = X := by
    have hD : D ⊆ X := by simp [D,insert_subset_iff,ha,hc,hd]
    exact (show D ∪ old.toFinset = X by rw [show old.toFinset = X \ D from toList_toFinset _,
      union_sdiff_of_subset hD])
  have hjoin : baseSet a c d old ∪ todo.toFinset = U := by
    rw [hbase,show todo.toFinset = U \ X from toList_toFinset _, union_sdiff_of_subset hX]
  have hj : ∀ y ∈ todo, y ∉ baseSet a c d old := by
    rw [hbase]
    exact fun y hy => (mem_sdiff.mp (mem_toList.mp hy)).2
  obtain ⟨hv,hcov⟩ := basis_spec hT hac (Ne.symm hout.1) (Ne.symm hout.2) old todo
    (by simp [old,D]) (nodup_toList _) hj hjoin.subset
  let r := basis T a c d old todo
  let s := r \ quartets X
  have hr : r ⊆ quartets U := fun q hq => (hv _ hq).1
  have hs : s ⊆ quartets U \ quartets X := by
    intro q hq
    obtain ⟨hq,hq'⟩ := mem_sdiff.mp hq
    exact mem_sdiff.mpr ⟨hr hq,hq'⟩
  have hsu : s ⊆ quartets U := hs.trans sdiff_subset
  have hfull : closure U T (quartets X ∪ s) = quartets U := by
    rw [show quartets X ∪ s = quartets X ∪ r from union_sdiff_self_eq_union]
    have hi := seeds_subset_closure (T := T) (union_subset (quartets_mono hX) hr)
    have hc' := hcov _ (closure_closed U T (quartets X ∪ r))
    rw [hbase,show todo.toFinset = U \ X from toList_toFinset _,
      union_sdiff_of_subset hX] at hc'
    exact Subset.antisymm (fun _ hq => (mem_closure_iff.mp hq).1)
      (hc' (subset_union_left.trans hi) (subset_union_right.trans hi))
  refine ⟨s,hs,?_,fun q hq => (hv _ (mem_sdiff.mp hq).1).2,hfull⟩
  apply Nat.le_antisymm _ (need_extra U X T s hx hsu hfull)
  have hle := (card_le_card (show s ⊆ r from sdiff_subset)).trans (basis_size T a c d old todo)
  simpa [todo,card_sdiff_of_subset hX] using hle

/-- `thm:min` The fewest extra seeds equal the number of outside taxa. -/
theorem extension_minimum (hT : Matching U T) (hX : X ⊆ U) (hx : 3 ≤ X.card) :
    IsLeast {k : ℕ | ∃ s ⊆ quartets U \ quartets X, s.card = k ∧
      closure U T (quartets X ∪ s) = quartets U} (U.card - X.card) := by
  constructor
  · obtain ⟨a,c,_,ha,hc,_,hac,_⟩ := two_lt_card_iff.mp hx
    obtain ⟨s,hs,hcard,_,hfull⟩ := anchored_extension hT hX hx ha hc hac
    exact ⟨s,hs,hcard,hfull⟩
  · rintro _ ⟨s,hs,rfl,hfull⟩
    exact need_extra _ _ _ _ hx (hs.trans sdiff_subset) hfull
/-- `thm:max` The maximum closure is exact for every feasible extra budget. -/
theorem extension_growth (hT : Matching U T) (hX : X ⊆ U) (hx : 3 ≤ X.card)
    (m : ℕ) (hm : m ≤ (quartets U \ quartets X).card) :
    IsGreatest {k : ℕ | ∃ s ⊆ quartets U \ quartets X, s.card = m ∧
      (closure U T (quartets X ∪ s)).card = k}
      ((min U.card (X.card + m)).choose 4) := by
  let M := min U.card (X.card + m)
  have upper (s : Finset (Finset α)) (hs : s ⊆ quartets U \ quartets X) (he : s.card = m) :
      (closure U T (quartets X ∪ s)).card ≤ M.choose 4 := by
    have h := extra_bound U X T s hx (hs.trans sdiff_subset)
    rw [he] at h
    have h' := closure_card_universe_bound U T (quartets X ∪ s)
    unfold M
    rcases le_total U.card (X.card + m) with e | e
    · rwa [min_eq_left e]
    · rwa [min_eq_right e]
  constructor
  · obtain ⟨Y,hxy,hyu,hy⟩ := exists_subsuperset_card_eq hX
      (show X.card ≤ M from le_min (card_le_card hX) (Nat.le_add_right _ _)) (min_le_left _ _)
    obtain ⟨s,hs,hsm,hfull⟩ := (extension_minimum (hT.restrict hyu) hxy hx).1
    have hsu : s ⊆ quartets U \ quartets X := by
      intro q hq
      obtain ⟨hq,hq'⟩ := mem_sdiff.mp (hs hq)
      exact mem_sdiff.mpr ⟨quartets_mono hyu hq,hq'⟩
    have hle : s.card ≤ m := by
      rw [hsm,hy]
      exact Nat.sub_le_iff_le_add'.mpr (min_le_right _ _)
    obtain ⟨r,hsr,hr,hrm⟩ := exists_subsuperset_card_eq hsu hle hm
    refine ⟨r,hr,hrm,Nat.le_antisymm (upper _ hr hrm) ?_⟩
    have hin : quartets X ∪ s ⊆ closure U T (quartets X ∪ r) := by
      apply Subset.trans (union_subset_union (Subset.refl _) hsr)
      exact seeds_subset_closure (union_subset (quartets_mono hX) (hr.trans sdiff_subset))
    have hcov := closure_least hin ((closure_closed U T _).restrict hyu)
    rw [hfull] at hcov
    rw [← show Y.card = min U.card (X.card + m) from hy,← card_powersetCard]
    exact card_le_card hcov
  · rintro _ ⟨s,hs,hm,rfl⟩
    exact upper _ hs hm

/-- `thm:min` The minimum applies to every table satisfying the partner restriction. -/
theorem minimum_for_table (hT : Matching U T) (hu : 3 ≤ U.card) :
    IsLeast {k : ℕ | ∃ s ⊆ quartets U, s.card = k ∧ closure U T s = quartets U}
      (U.card - 3) := by
  obtain ⟨X,hX,hx⟩ := exists_subset_card_eq hu
  simpa [quartets_empty (show X.card < 4 by omega),hx] using
    extension_minimum hT hX hx.ge

/-- `thm:max` The sharp amplification formula holds on each fixed table satisfying the partner restriction. -/
theorem exact_growth (hT : Matching U T) (m : ℕ) (hm : m ≤ U.card.choose 4) :
    IsGreatest {k : ℕ | ∃ s ⊆ quartets U, s.card = m ∧
      (closure U T s).card = k}
      ((min U.card (m + 3)).choose 4) := by
  by_cases hn : 3 ≤ U.card
  · obtain ⟨X,hX,hx⟩ := exists_subset_card_eq hn
    have he := quartets_empty (show X.card < 4 by omega)
    have hc : m ≤ (quartets U \ quartets X).card := by rw [he,sdiff_empty,quartets,card_powersetCard]; exact hm
    simpa [he,hx,Nat.add_comm 3 m] using extension_growth hT hX hx.ge m hc
  have hm' : m = 0 := Nat.eq_zero_of_le_zero
    (hm.trans_eq (Nat.choose_eq_zero_of_lt (by omega)))
  have hz : (closure U T ∅).card = 0 := Nat.eq_zero_of_le_zero
    ((closure_card_universe_bound U T ∅).trans_eq (Nat.choose_eq_zero_of_lt (by omega)))
  rw [hm', min_eq_left (by omega : U.card ≤ 0 + 3), Nat.choose_eq_zero_of_lt (by omega)]
  constructor
  · exact ⟨∅,empty_subset _,rfl,hz⟩
  rintro _ ⟨s,_,hs,rfl⟩
  rw [card_eq_zero.mp hs,hz]

end BlobAmplification
