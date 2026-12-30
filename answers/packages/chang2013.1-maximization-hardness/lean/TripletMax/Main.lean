module

public import TripletMax.TreeBridge
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace TripletMax

theorem alternatives_exact (r s : Resolution) :
    s ≠ r ↔ s = next r ∨ s = prev r := by
  cases r <;> cases s <;> decide

theorem alternatives_distinct (r : Resolution) : next r ≠ prev r := by
  cases r <;> decide

/-- `lem:profile` The profile length doubles. -/
theorem complement_length (P : Profile) : (complement P).length = 2 * P.length := by
  induction P with
  | nil => rfl
  | cons q P ih => simp only [complement, List.length_cons, ih]; omega

/-- `lem:profile` The label union is preserved. -/
theorem complement_usedTaxa (P : Profile) : usedTaxa (complement P) = usedTaxa P := by
  induction P with
  | nil => rfl
  | cons q P ih => simp [complement, usedTaxa, ih]

theorem complement_feasible_iff (P : Profile) (t : Tree) :
    Feasible (complement P) t ↔ Feasible P t := by
  simp only [Feasible, complement_usedTaxa]

/-- `lem:profile` Triple predicates are preserved and reflected. -/
theorem complement_taxa_predicate (P : Profile) (F : Triple → Prop) :
    (∀ q ∈ complement P, F q.taxa) ↔ ∀ q ∈ P, F q.taxa := by
  induction P with
  | nil => simp [complement]
  | cons q P ih =>
      constructor
      · intro h p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact h { p with resolution := next p.resolution } (by simp [complement])
        · exact ih.mp (fun x hx => h x (by simp [complement, hx])) p hp
      · intro h p hp
        simp only [complement, List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact h q (by simp)
        · exact h q (by simp)
        · exact ih.mpr (fun x hx => h x (by simp [hx])) p hp

/-- `lem:profile` A common taxon is preserved. -/
theorem common_taxon_preserved (P : Profile) (x : ℕ) :
    (∀ q ∈ complement P, x ∈ q.taxa.labels) ↔ ∀ q ∈ P, x ∈ q.taxa.labels := by
  exact complement_taxa_predicate P (fun q => x ∈ q.labels)

theorem labels_subset_usedTaxa (P : Profile) (q : Query) (hq : q ∈ P) :
    q.taxa.labels ⊆ usedTaxa P := by
  induction P with
  | nil => simp at hq
  | cons p P ih =>
      rcases List.mem_cons.mp hq with h | h
      · subst q
        exact Finset.subset_union_left
      · exact Finset.Subset.trans (ih h) Finset.subset_union_right

theorem feasible_present (P : Profile) (t : Tree) (h : Feasible P t) : Present t P := by
  intro q hq
  rw [h.2]
  exact labels_subset_usedTaxa P q hq

theorem present_complement_iff (P : Profile) (t : Tree) :
    Present t (complement P) ↔ Present t P := by
  induction P with
  | nil => simp [Present, complement]
  | cons q P ih =>
      constructor
      · intro h p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact h { p with resolution := next p.resolution } (by simp [complement])
        · have htail : Present t (complement P) := fun x hx =>
            h x (by simp [complement, hx])
          exact ih.mp htail p hp
      · intro h p hp
        simp only [complement, List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact h q (by simp)
        · exact h q (by simp)
        · have htail : Present t P := fun x hx => h x (by simp [hx])
          exact ih.mpr htail p hp

theorem complement_pair_dup (t : Tree) (q : Query)
    (ht : WellFormed t) (hq : q.taxa.labels ⊆ leaves t) :
    dup t q.taxa (next q.resolution) + dup t q.taxa (prev q.resolution) =
      1 + (if q.resolution = induced t q.taxa then 1 else 0) := by
  rw [dup_eq_mismatch t q.taxa (next q.resolution) ht hq,
    dup_eq_mismatch t q.taxa (prev q.resolution) ht hq]
  cases q.resolution <;> cases induced t q.taxa <;> decide

/-- `lem:profile` The complementary duplication score is length plus agreement. -/
theorem complement_dup_score (t : Tree) (P : Profile)
    (ht : WellFormed t) (hP : Present t P) :
    dupTotal t (complement P) = P.length + agreement t P := by
  induction P with
  | nil => rfl
  | cons q P ih =>
      have hq : q.taxa.labels ⊆ leaves t := hP q (by simp)
      have htail : Present t P := fun p hp => hP p (by simp [hp])
      have hpair := complement_pair_dup t q ht hq
      have hrec := ih htail
      simp only [complement, dupTotal, agreement, List.length_cons] at ⊢
      omega

theorem rf_total_eq_twice (t : Tree) (P : Profile)
    (ht : WellFormed t) (hP : Present t P) :
    rfTotal t P = 2 * dupTotal t P := by
  induction P with
  | nil => rfl
  | cons q P ih =>
      have hq : q.taxa.labels ⊆ leaves t := hP q (by simp)
      have htail : Present t P := fun p hp => hP p (by simp [hp])
      rw [rfTotal, dupTotal, rf_eq_twice_dup t q.taxa q.resolution ht hq, ih htail]
      omega

/-- `lem:profile` The complementary RF score is twice length plus twice agreement. -/
theorem complement_rf_score (t : Tree) (P : Profile)
    (ht : WellFormed t) (hP : Present t P) :
    rfTotal t (complement P) = 2 * (P.length + agreement t P) := by
  rw [rf_total_eq_twice t (complement P) ht ((present_complement_iff P t).mpr hP),
    complement_dup_score t P ht hP]

theorem dup_threshold (t : Tree) (P : Profile) (k : ℕ) (h : Feasible P t) :
    P.length + k ≤ dupTotal t (complement P) ↔ k ≤ agreement t P := by
  rw [complement_dup_score t P h.1 (feasible_present P t h)]
  omega

theorem rf_threshold (t : Tree) (P : Profile) (k : ℕ) (h : Feasible P t) :
    2 * (P.length + k) ≤ rfTotal t (complement P) ↔ k ≤ agreement t P := by
  rw [complement_rf_score t P h.1 (feasible_present P t h)]
  omega

/-- `thm:minus` Duplication threshold equivalence. -/
theorem dup_decision_reduction (P : Profile) (k : ℕ) :
    (∃ t, Feasible (complement P) t ∧ P.length + k ≤ dupTotal t (complement P)) ↔
    (∃ t, Feasible P t ∧ k ≤ agreement t P) := by
  constructor
  · rintro ⟨t, ht, hscore⟩
    have ht' := (complement_feasible_iff P t).mp ht
    exact ⟨t, ht', (dup_threshold t P k ht').mp hscore⟩
  · rintro ⟨t, ht, hscore⟩
    exact ⟨t, (complement_feasible_iff P t).mpr ht, (dup_threshold t P k ht).mpr hscore⟩

/-- `thm:minus` RF threshold equivalence. -/
theorem rf_decision_reduction (P : Profile) (k : ℕ) :
    (∃ t, Feasible (complement P) t ∧ 2 * (P.length + k) ≤ rfTotal t (complement P)) ↔
    (∃ t, Feasible P t ∧ k ≤ agreement t P) := by
  constructor
  · rintro ⟨t, ht, hscore⟩
    have ht' := (complement_feasible_iff P t).mp ht
    exact ⟨t, ht', (rf_threshold t P k ht').mp hscore⟩
  · rintro ⟨t, ht, hscore⟩
    exact ⟨t, (complement_feasible_iff P t).mpr ht, (rf_threshold t P k ht).mpr hscore⟩

/-- `thm:minus` Duplication equivalence within any candidate class. -/
theorem restricted_dup_decision_reduction (P : Profile) (k : ℕ) (K : Tree → Prop) :
    (∃ t, Feasible (complement P) t ∧ K t ∧ P.length + k ≤ dupTotal t (complement P)) ↔
    (∃ t, Feasible P t ∧ K t ∧ k ≤ agreement t P) := by
  constructor
  · rintro ⟨t, ht, hK, hscore⟩
    have ht' := (complement_feasible_iff P t).mp ht
    exact ⟨t, ht', hK, (dup_threshold t P k ht').mp hscore⟩
  · rintro ⟨t, ht, hK, hscore⟩
    exact ⟨t, (complement_feasible_iff P t).mpr ht, hK,
      (dup_threshold t P k ht).mpr hscore⟩

/-- `thm:minus` RF equivalence within any candidate class. -/
theorem restricted_rf_decision_reduction (P : Profile) (k : ℕ) (K : Tree → Prop) :
    (∃ t, Feasible (complement P) t ∧ K t ∧ 2 * (P.length + k) ≤ rfTotal t (complement P)) ↔
    (∃ t, Feasible P t ∧ K t ∧ k ≤ agreement t P) := by
  constructor
  · rintro ⟨t, ht, hK, hscore⟩
    have ht' := (complement_feasible_iff P t).mp ht
    exact ⟨t, ht', hK, (rf_threshold t P k ht').mp hscore⟩
  · rintro ⟨t, ht, hK, hscore⟩
    exact ⟨t, (complement_feasible_iff P t).mpr ht, hK,
      (rf_threshold t P k ht).mpr hscore⟩

/-- `cor:mixtures` Duplication preserves the complete score order. -/
theorem dup_order_iff (P : Profile) (s t : Tree)
    (hs : Feasible P s) (ht : Feasible P t) :
    dupTotal s (complement P) ≤ dupTotal t (complement P) ↔
      agreement s P ≤ agreement t P := by
  rw [complement_dup_score s P hs.1 (feasible_present P s hs),
    complement_dup_score t P ht.1 (feasible_present P t ht)]
  omega

/-- `cor:mixtures` Exact duplication gap. -/
theorem exact_dup_gap (P : Profile) (s t : Tree)
    (hs : Feasible P s) (ht : Feasible P t) :
    dupTotal s (complement P) - dupTotal t (complement P) =
      agreement s P - agreement t P := by
  rw [complement_dup_score s P hs.1 (feasible_present P s hs),
    complement_dup_score t P ht.1 (feasible_present P t ht)]
  omega

/-- `lem:profile` The multiplicity of each taxon triple doubles. -/
theorem complement_block_count (P : Profile) (q : Triple) :
    ((complement P).map Query.taxa).count q = 2 * (P.map Query.taxa).count q := by
  induction P with
  | nil => rfl
  | cons p P ih =>
      by_cases h : p.taxa = q
      · simp [complement, h, ih]; omega
      · simp [complement, h, ih]

/-- `cor:mixtures` Weighted sum of duplication and RF. -/
theorem combined_score (t : Tree) (P : Profile) (a b : ℕ) (h : Feasible P t) :
    a * dupTotal t (complement P) + b * rfTotal t (complement P) =
      (a + 2 * b) * (P.length + agreement t P) := by
  rw [complement_dup_score t P h.1 (feasible_present P t h),
    complement_rf_score t P h.1 (feasible_present P t h)]
  ring

/-- `cor:mixtures` Every nonzero nonnegative combination preserves the score order. -/
theorem combined_order_iff (P : Profile) (s t : Tree) (a b : ℕ)
    (hc : 0 < a + 2 * b) (hs : Feasible P s) (ht : Feasible P t) :
    a * dupTotal s (complement P) + b * rfTotal s (complement P) ≤
      a * dupTotal t (complement P) + b * rfTotal t (complement P) ↔
      agreement s P ≤ agreement t P := by
  rw [combined_score s P a b hs, combined_score t P a b ht]
  constructor
  · intro h
    by_contra hn
    have hgt : agreement t P < agreement s P := Nat.lt_of_not_ge hn
    have hm := Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hgt P.length) hc
    exact (not_lt_of_ge h) hm
  · intro h
    exact Nat.mul_le_mul_left (a + 2 * b) (Nat.add_le_add_left h P.length)

/-- `lem:errors` Duplication scale and gap under a general agreement bound. -/
theorem l_reduction_bounds_general (m C c d : ℕ) (hbound : m ≤ d * C) :
    m + C ≤ (d + 1) * C ∧ (m + C) - (m + c) = C - c := by
  constructor
  · nlinarith
  · omega

/-- `lem:errors` Rational relative error transfer. -/
theorem approximation_transfer_general (m C c ε d : ℚ)
    (hε : 0 ≤ ε) (hbound : m ≤ d * C)
    (happrox : (1 - ε) * (m + C) ≤ m + c) :
    (1 - (d + 1) * ε) * C ≤ c := by
  have hscale := mul_le_mul_of_nonneg_left hbound hε
  nlinarith

/-- `lem:errors` Duplication scale from a third of the profile. -/
theorem l_reduction_bounds (m C c : ℕ) (hthird : m ≤ 3 * C) :
    m + C ≤ 4 * C ∧ (m + C) - (m + c) = C - c := by
  omega

/-- `lem:errors` Relative error transfer from a third of the profile. -/
theorem approximation_transfer (m C c ε : ℚ)
    (hε : 0 ≤ ε) (hthird : m ≤ 3 * C)
    (happrox : (1 - ε) * (m + C) ≤ m + c) :
    (1 - 4 * ε) * C ≤ c := by
  have hscale := mul_le_mul_of_nonneg_left hthird hε
  nlinarith

end TripletMax
