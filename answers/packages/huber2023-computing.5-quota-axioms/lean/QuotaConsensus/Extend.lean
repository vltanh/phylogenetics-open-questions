module

public import QuotaConsensus.Voting

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]


omit [Fintype α] in
theorem pair_symm (a b : SP α) (h : PairOK a b) : PairOK b a := by
  have h4 : (Disjoint b.1 a.1 ∧ b.2 = a.2 ∧ b.2 ≠ ∅) ↔
      (Disjoint a.1 b.1 ∧ a.2 = b.2 ∧ a.2 ≠ ∅) := by
    rw [disjoint_comm]
    constructor
    · rintro ⟨hd, he, hn⟩
      exact ⟨hd, he.symm, he ▸ hn⟩
    · rintro ⟨hd, he, hn⟩
      exact ⟨hd, he.symm, he ▸ hn⟩
  unfold PairOK
  rw [h4, disjoint_comm (a := b.1 ∪ b.2)]
  unfold PairOK ExactlyOne at h
  unfold ExactlyOne
  rcases h with ⟨hx, hy, hz, hw⟩ | ⟨hy, hx, hz, hw⟩ | ⟨hz, hx, hy, hw⟩ | ⟨hw, hx, hy, hz⟩
  · exact Or.inr (Or.inl ⟨hx, hy, hz, hw⟩)
  · exact Or.inl ⟨hy, hx, hz, hw⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hz, hy, hx, hw⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hw, hy, hx, hz⟩))

theorem root_pair {a : SP α} (ha : Valid a) (hne : (univ, ∅) ≠ a) :
    PairOK (univ, ∅) a := by
  obtain ⟨⟨x, hx⟩, hd⟩ := ha
  refine Or.inr (Or.inl ⟨⟨Ne.symm hne, Or.inl (subset_univ _)⟩, ?_, ?_, ?_⟩)
  · rintro ⟨_, h | h | h⟩
    · apply hne
      have hA : (univ : Finset α) ⊆ a.1 := by simpa using h
      have hB : a.2 = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
        disjoint_left.mp hd (hA (mem_univ y)) hy
      exact Prod.ext (Subset.antisymm hA (subset_univ _)) hB.symm
    · exact disjoint_left.mp hd hx (h (mem_union_left _ (mem_univ x)))
    · exact h.2.2 rfl
  · intro h
    exact disjoint_left.mp h (mem_union_left _ (mem_univ x)) (mem_union_left _ hx)
  · exact fun h => h.2.2 rfl

omit [Fintype α] in
theorem tip_pair {a : SP α} (ha : Valid a) (x : α) (hne : ({x}, ∅) ≠ a) :
    PairOK ({x}, ∅) a := by
  have no : ¬Below a ({x}, ∅) := by
    rintro ⟨_, h | h | h⟩
    · have hS : a.1 ⊆ {x} := fun _ hy => h (mem_union_left _ hy)
      have hA := (subset_singleton_iff.mp hS).resolve_left ha.1.ne_empty
      have hB : a.2 = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro y hy
        exact disjoint_left.mp ha.2 (by rw [hA]; exact h (mem_union_right _ hy)) hy
      exact hne (Prod.ext hA.symm hB.symm)
    · obtain ⟨y, hy⟩ := ha.1
      exact notMem_empty y (h (mem_union_left _ hy))
    · exact h.2.2 h.2.1
  have test : Below ({x}, ∅) a ↔ x ∈ a.1 ∪ a.2 := by simp [Below, hne]
  have far : Disjoint (({x} : Finset α) ∪ ∅) (a.1 ∪ a.2) ↔ x ∉ a.1 ∪ a.2 := by simp
  by_cases hx : x ∈ a.1 ∪ a.2
  · exact Or.inl ⟨test.mpr hx, no, fun h => far.mp h hx, fun h => h.2.2 rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨far.mpr hx, fun h => hx (test.mp h), no,
      fun h => h.2.2 rfl⟩))

variable {β : Type*} [DecidableEq β] (e : α ↪ β)

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem lift_injective : Function.Injective (liftPair e) := by
  intro a b h
  exact Prod.ext (map_injective e (congrArg Prod.fst h)) (map_injective e (congrArg Prod.snd h))

omit [Fintype α] in
theorem lift_valid {a : SP α} (ha : Valid a) : Valid (liftPair e a) := by
  exact ⟨map_nonempty.mpr ha.1, (disjoint_map e).mpr ha.2⟩

omit [Fintype α] in
theorem lift_kind (a : SP α) : kind (liftPair e a) = kind a := by
  simp [kind, liftPair]

omit [Fintype α] in
theorem lift_below (a b : SP α) : Below (liftPair e a) (liftPair e b) ↔ Below a b := by
  unfold Below
  rw [ne_eq, (lift_injective e).eq_iff]
  simp only [liftPair, ← map_union, map_subset_map, map_ssubset_map, (map_injective e).eq_iff,
    ne_eq, map_eq_empty]

omit [Fintype α] in
theorem lift_pair (a b : SP α) : PairOK (liftPair e a) (liftPair e b) ↔ PairOK a b := by
  unfold PairOK
  rw [lift_below, lift_below]
  simp only [liftPair, ← map_union, disjoint_map, (map_injective e).eq_iff, ne_eq, map_eq_empty]

omit [Fintype α] in
theorem lift_forbidden (a b c : SP α) :
    Forbidden (liftPair e a) (liftPair e b) (liftPair e c) ↔ Forbidden a b c := by
  simp only [Forbidden, liftPair, ← map_union, disjoint_map, (map_injective e).eq_iff, ne_eq,
    map_eq_empty, map_subset_map]

variable [Fintype β]

omit [Fintype α] [DecidableEq α] in
theorem extend_mem {F : System α} {a : SP β} :
    a ∈ extendBallot e F ↔ a = (univ, ∅) ∨ (∃ x, a = ({x}, ∅)) ∨
      ∃ b ∈ F, a = liftPair e b := by
  simp [extendBallot, eq_comm]

omit [Fintype α] [DecidableEq α] in
theorem extend_nonempty {F : System α} {a : SP β} (ha : a ∈ extendBallot e F)
    (hne : a.2 ≠ ∅) : ∃ b ∈ F, a = liftPair e b := by
  rcases (extend_mem e).mp ha with rfl | ⟨x, rfl⟩ | hl
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact hl


theorem extend_compatible {F : System α} (hF : Compatible F) : Compatible (extendBallot e F) := by
  obtain ⟨x, _⟩ := (hF.valid _ hF.root).1
  have valid : ∀ a ∈ extendBallot e F, Valid a := by
    intro a ha
    rcases (extend_mem e).mp ha with rfl | ⟨y, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨⟨e x, mem_univ _⟩, disjoint_empty_right _⟩
    · exact ⟨singleton_nonempty _, disjoint_empty_right _⟩
    · exact lift_valid e (hF.valid _ hb)
  refine ⟨valid, (extend_mem e).mpr (Or.inl rfl),
    fun y => (extend_mem e).mpr (Or.inr (Or.inl ⟨y, rfl⟩)), ?_, ?_, ?_⟩
  · intro a ha hn
    obtain ⟨b, hb, rfl⟩ := extend_nonempty e ha hn
    have hn' : b.2 ≠ ∅ := by simpa [liftPair] using hn
    exact (extend_mem e).mpr (Or.inr (Or.inr
      ⟨_, hF.stems _ hb hn', by simp [liftPair, stem]⟩))
  · intro a ha b hb hne
    rcases (extend_mem e).mp ha with rfl | ⟨y, rfl⟩ | ⟨c, hc, rfl⟩
    · exact root_pair (valid b hb) hne
    · exact tip_pair (valid b hb) y hne
    rcases (extend_mem e).mp hb with rfl | ⟨y, rfl⟩ | ⟨d, hd, rfl⟩
    · exact pair_symm _ _ (root_pair (valid _ ha) hne.symm)
    · exact pair_symm _ _ (tip_pair (valid _ ha) y hne.symm)
    · exact (lift_pair e c d).mpr (hF.pairs c hc d hd (fun h => hne (congrArg _ h)))
  · intro a ha b hb c hc bad
    have na := bad.2.2.1
    have nb : b.2 ≠ ∅ := by rw [← bad.1]; exact na
    have nc : c.2 ≠ ∅ := by rw [← bad.2.1]; exact nb
    obtain ⟨a, ha', rfl⟩ := extend_nonempty e ha na
    obtain ⟨b, hb', rfl⟩ := extend_nonempty e hb nb
    obtain ⟨c, hc', rfl⟩ := extend_nonempty e hc nc
    exact hF.triples a ha' b hb' c hc' ((lift_forbidden e a b c).mp bad)

theorem lift_mem {F : System α} (hF : Compatible F) (a : SP α) :
    liftPair e a ∈ extendBallot e F ↔ a ∈ F := by
  constructor
  · rw [extend_mem]
    rintro (h | ⟨x, h⟩ | ⟨b, hb, h⟩)
    · have h1 : a.1 = univ := eq_univ_of_forall fun y =>
        (mem_map' e).mp (by rw [show a.1.map e = univ from congrArg Prod.fst h]; simp)
      have h2 : a.2 = ∅ := map_eq_empty.mp (congrArg Prod.snd h)
      rw [show a = (univ, ∅) from Prod.ext h1 h2]
      exact hF.root
    · have h1 : a.1.map e = {x} := congrArg Prod.fst h
      have h2 : a.2 = ∅ := map_eq_empty.mp (congrArg Prod.snd h)
      obtain ⟨y, hy, rfl⟩ := mem_map.mp (h1.symm ▸ mem_singleton_self x : x ∈ a.1.map e)
      have ha : a.1 = {y} := map_injective e (by simpa using h1)
      rw [show a = ({y}, ∅) from Prod.ext ha h2]
      exact hF.tips y
    · exact (lift_injective e h).symm ▸ hb
  · intro h
    exact (extend_mem e).mpr (Or.inr (Or.inr ⟨a, h, rfl⟩))

end QuotaConsensus
