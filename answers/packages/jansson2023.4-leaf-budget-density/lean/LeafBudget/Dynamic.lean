module

public import LeafBudget.Rows

@[expose] public section
namespace LeafBudget
noncomputable section
attribute [local instance] Classical.propDecidable
open Finset

variable {U V S A B C X Y : Labels} {H K G : Family}

variable {ι : Type*} [DecidableEq ι] {t : ι → Triplet} {w : ι → ℚ} {I : Finset ι}
    {L : Table}

theorem tables (hp : Plan t w U B I L) :
    B ⊆ U ∧ supported I t U ∧ L = Row U B (score I t w) := by
  induction hp with
  | atom hi =>
    refine ⟨Subset.rfl, hi, ?_⟩
    funext A G n q
    exact propext bag_value.symm
  | hide _ a ih =>
    obtain ⟨sub, hi, rfl⟩ := ih
    refine ⟨a.trans sub, hi, ?_⟩
    funext A G n q
    exact propext (forget a).symm
  | attach _ _ share disj hl hr =>
    obtain ⟨_, hi, rfl⟩ := hl
    obtain ⟨b, hj, rfl⟩ := hr
    refine ⟨b.trans subset_union_right, ?_, ?_⟩
    · intro i hi'
      rcases mem_union.mp hi' with inl | inr
      · exact (hi _ inl).trans subset_union_left
      · exact (hj _ inr).trans subset_union_right
    · rw [score_union hi hj disj]
      funext A G n q
      exact propext (join_iff share b).symm

theorem budget_threshold (hp : Plan t w U B I L) (n : ℕ) (hn : 0 < n) (q : ℚ) :
    (∃ A G, L A G n q) ↔
      ∃ S H, BudgetFeasible U n S ∧ TreeOn S H ∧ q ≤ score I t w S H := by
  rw [(tables hp).2.2]
  constructor
  · rintro ⟨A, G, S, hs, H, h, _, _, cnt, le⟩
    have ne := card_pos.mp (cnt.symm ▸ hn : 0 < S.card)
    exact ⟨_, _, ⟨hs, cnt, ne⟩, full_strip h ne, by rw [erase_nil]; exact le⟩
  · rintro ⟨S, H, ⟨a, e, _⟩, h, le⟩
    have hn : ∅ ∉ H := fun hx => (h.2.2.2.1 _ hx).1.ne_empty rfl
    refine ⟨_, _, S, a, _, full_pad h, rfl, rfl, e, ?_⟩
    rwa [← erase_nil, erase_insert hn]

theorem budget_max (hp : Plan t w U B I L) (n : ℕ) (hn : 0 < n) (hu : n ≤ U.card) :
    ∃ S H, BudgetFeasible U n S ∧ TreeOn S H ∧
      (∃ A G, L A G n (score I t w S H)) ∧
      (∀ A G q, L A G n q → q ≤ score I t w S H) ∧
      ∀ D K, BudgetFeasible U n D → TreeOn D K → score I t w D K ≤ score I t w S H := by
  let F := (U.powerset ×ˢ U.powerset.powerset).filter
    (fun p => BudgetFeasible U n p.1 ∧ TreeOn p.1 p.2)
  have mem (S : Labels) (H : Family) :
      (S, H) ∈ F ↔ BudgetFeasible U n S ∧ TreeOn S H := by
    refine ⟨fun h => (mem_filter.mp h).2, fun p => mem_filter.mpr ⟨?_, p⟩⟩
    refine mem_product.mpr ⟨mem_powerset.mpr p.1.1, mem_powerset.mpr ?_⟩
    intro C hc
    exact mem_powerset.mpr (((p.2.2.2.2.1 C hc).2).trans p.1.1)
  obtain ⟨X, hx, e⟩ := exists_subset_card_eq hu
  have ne := card_pos.mp (e.symm ▸ hn : 0 < X.card)
  have fn : F.Nonempty :=
    ⟨_, (mem X (caterpillar X)).mpr ⟨⟨hx, e, ne⟩, caterpillar_tree ne⟩⟩
  obtain ⟨⟨S, H⟩, hm, best⟩ := exists_max_image F (fun p => score I t w p.1 p.2) fn
  obtain ⟨bud, tree⟩ := (mem S H).mp hm
  refine ⟨S, H, bud, tree, (budget_threshold hp n hn _).mpr ⟨_, _, bud, tree, le_rfl⟩,
    ?_, fun D K d k => best (D, K) ((mem D K).mpr ⟨d, k⟩)⟩
  intro A G q row
  obtain ⟨D, K, d, k, le⟩ := (budget_threshold hp n hn q).mp ⟨_, _, row⟩
  exact le.trans (best (D, K) ((mem D K).mpr ⟨d, k⟩))

end
end LeafBudget
