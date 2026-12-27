module

public import SubnetworkRepair.Merger

set_option autoImplicit false

@[expose] public section

namespace SubnetworkRepairProof

open SubnetworkRepairDraft

open Finset

lemma weight_one {I : Type*} (S : Finset I) :
    weightOn (fun _ => 1) S = S.card := by
  simp [weightOn]

lemma unit_split {I : Type*} [DecidableEq I] (S : Finset I) (t : ℕ) :
    (∃ side ⊆ S, weightOn (fun _ => 1) side ≤ t ∧ weightOn (fun _ => 1) (S \ side) ≤ t) ↔
      S.card ≤ 2*t := by
  simp only [weight_one, Nat.cast_le, unit_budget_partition_criterion]

lemma erasure_margin {I : Type*} [DecidableEq I] (S A : Finset I)
    (sub : S ⊆ A) (t e : ℕ) :
    (∀ E ⊆ A, E.card ≤ e → t < (S \ E).card) ↔ t + e < S.card := by
  constructor
  · intro h
    obtain ⟨E,hE,he,hcut⟩ := subset_at_most S e
    have := h E (hE.trans sub) he
    omega
  · intro h E _ he
    have := card_le_card_sdiff_add_card (s := S) (t := E)
    omega

lemma differing_erase {I A : Type*} [DecidableEq I] [DecidableEq A] (S E : Finset I)
    (left right : I → A) :
    differing (S \ E) left right = differing S left right \ E := by
  ext
  simp only [differing,mem_sdiff,mem_filter]
  tauto

lemma reserves_mutable {I A N G R : Type*} [DecidableEq I]
    (p : Merger I A N G R) (active : Finset I) (t : ℕ) (mutable : p.mutableEvents) :
    p.reserves active (fun _ => 1) t ↔
      ∀ n r, p.event n r → t < (p.support n r ∩ active).card := by
  unfold Merger.reserves
  simp only [weight_one, Nat.cast_lt]
  constructor
  · intro h n r hr
    rcases h n r hr with hcard | ⟨i,hi,hf⟩
    · exact hcard
    obtain ⟨a,ha,hne⟩ := mutable n r hr i (mem_inter.mp hi).1
    exact (hne (hf a ha)).elim
  · exact fun h n r hr => Or.inl (h n r hr)

theorem unit_robustness {I A N G R : Type*} [DecidableEq I] [DecidableEq A]
    (p : Merger I A N G R) (active : Finset I) (score : N → ℝ)
    (t e : ℕ) (mutable : p.mutableEvents) :
    (∀ E ⊆ active, E.card ≤ e → p.uniform (active \ E) (fun _ => 1) score t) ↔
      (∀ n r, p.event n r → t + e < (p.support n r ∩ active).card) ∧
      (∀ a b, a ≠ b → p.guide a = p.guide b →
        2*t + e < (differing active (p.record a) (p.record b)).card) := by
  have equiv (E : Finset I) :
      p.uniform (active \ E) (fun _ => 1) score t ↔
        (∀ n r, p.event n r → t < ((p.support n r ∩ active) \ E).card) ∧
        (∀ a b, a ≠ b → p.guide a = p.guide b →
          2*t < (differing active (p.record a) (p.record b) \ E).card) := by
    rw [uniform_repair _ _ _ _ _ (fun _ => zero_le_one), reserves_mutable _ _ _ mutable]
    simp only [Merger.separated,unit_split,not_le,differing_erase,inter_sdiff_assoc]
  simp only [equiv]
  constructor
  · intro h
    constructor
    · intro n r hr
      exact (erasure_margin _ active inter_subset_right t e).mp fun E hE he =>
        (h E hE he).1 n r hr
    · intro a b hab hg
      exact (erasure_margin _ active (filter_subset _ _) (2*t) e).mp fun E hE he =>
        (h E hE he).2 a b hab hg
  · rintro ⟨s,d⟩ E hE he
    constructor
    · intro n r hr
      exact (erasure_margin _ active inter_subset_right t e).mpr (s n r hr) E hE he
    · intro a b hab hg
      exact (erasure_margin _ active (filter_subset _ _) (2*t) e).mpr (d a b hab hg) E hE he

theorem exact_unit_ambiguity
    {I T A G N : Type*} [DecidableEq I] [DecidableEq A]
    (active : Finset I) (coverage : T → Finset I) (record : N → I → A) (guide : N → G)
    (d t e : ℕ) (lower : ∀ q, d ≤ (coverage q ∩ active).card)
    (attains : ∃ q, (coverage q ∩ active).card = d)
    (separation : ∀ a b, a ≠ b → guide a = guide b →
      ∃ q, coverage q ∩ active ⊆ differing active (record a) (record b))
    (witness : ∀ q, ∃ a b, a ≠ b ∧ guide a = guide b ∧
      differing active (record a) (record b) = coverage q ∩ active) :
    (∃ E ⊆ active, E.card ≤ e ∧ ∃ a b observed, a ≠ b ∧ guide a = guide b ∧
      (differing (active \ E) (record a) observed).card ≤ t ∧
      (differing (active \ E) (record b) observed).card ≤ t) ↔ d ≤ 2*t + e := by
  obtain ⟨lo,a,b,hab,hg,eq⟩ :=
    exact_minimum_hamming active coverage record guide d lower attains separation witness
  have cost (S : Finset I) (u v : I → A) :
      errorCost S (fun _ => 1) u v ≤ t ↔ (differing S u v).card ≤ t := by
    rw [errorCost,weight_one,Nat.cast_le]
  constructor
  · rintro ⟨E,_,he,m,n,o,hmn,hg',hm,hn⟩
    have hs := split_of_conflict (fun _ => zero_le_one) Subset.rfl
      ((cost _ _ _).mpr hm) ((cost _ _ _).mpr hn)
    have hc := (unit_split _ t).mp hs
    rw [differing_erase] at hc
    have := card_le_card_sdiff_add_card (s := differing active (record m) (record n)) (t := E)
    have := lo m n hmn hg'
    omega
  · intro h
    obtain ⟨E,hE,he,hcut⟩ := subset_at_most (differing active (record a) (record b)) e
    have hc : (differing (active \ E) (record a) (record b)).card ≤ 2*t := by
      rw [differing_erase,hcut]
      omega
    obtain ⟨side,_,ha,hb⟩ := (unit_split _ t).mpr hc
    obtain ⟨ea,eb⟩ := mixed_cost (fun _ => zero_le_one) ha hb
    exact ⟨E,hE.trans (filter_subset _ _),he,a,b,_,hab,hg,(cost _ _ _).mp ea,(cost _ _ _).mp eb⟩

end SubnetworkRepairProof
