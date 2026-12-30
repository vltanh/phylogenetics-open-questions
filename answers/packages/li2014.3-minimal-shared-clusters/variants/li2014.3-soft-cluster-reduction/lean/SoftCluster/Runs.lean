module

public import SoftCluster.RunDefs
public import SoftCluster.Greedy

@[expose] public section

namespace SoftCluster

universe u
variable {α : Type u} [DecidableEq α] [Fintype α]

theorem legal_zero {F : Finset (Finset α)} {k : ℕ} :
    LegalRun F k 0 ↔ GreedyRun F k := by
  constructor
  · intro run
    suffices ∀ d, LegalRun F k d → d = 0 → GreedyRun F k from this 0 run rfl
    clear run
    intro d h
    induction h with
    | stop F single => exact fun _ => .stop F single
    | minimal F A hA _ ih => exact fun hd => .step F A hA (ih hd)
    | skip => exact fun hd => False.elim (Nat.succ_ne_zero _ hd)
  · intro run
    induction run with
    | stop F single => exact .stop F single
    | step F A hA _ ih => exact .minimal F A hA ih

theorem lift_legal (F : Finset (Finset α)) (A : Finset α)
    (hA : Stable F A) (size : 2 ≤ A.card) (H : Finset (Finset (Quotient A)))
    (hH : Admissible (quotientFamily A F) H) :
    Admissible F (liftHierarchy A H) ∧ A ∈ liftHierarchy A H ∧
      (liftHierarchy A H).card = H.card + A.card := by
  have hn : A.Nonempty := Finset.card_pos.mp (by omega)
  have hh := lift_admissible_core F A hn hA H hH
  exact ⟨hh.1, hh.2, lift_card A size H⟩

theorem skipped_lift (F : Finset (Finset α)) (A : Finset α)
    (hA : Stable F A) (size : 2 ≤ A.card) (skip : ¬ MinimalNontrivial F A)
    (H : Finset (Finset (Quotient A))) (hH : Admissible (quotientFamily A F) H) :
    ∃ K, Admissible F K ∧ K.card = H.card + A.card + 1 := by
  obtain ⟨hadm, _, hcard⟩ := lift_legal F A hA size H hH
  have inside : ¬ ∀ B, Stable F B → 2 ≤ B.card → B ⊆ A → B = A :=
    fun h => skip ⟨hA, size, h⟩
  push Not at inside
  obtain ⟨B, hB, hsize, hsub, hproper⟩ := inside
  have hn : B.Nonempty := Finset.card_pos.mp (by omega)
  have hfresh : B ∉ liftHierarchy A H := by
    intro hb
    rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨D, _, hD⟩ := Finset.mem_image.mp hb
      have hs := saturated_pull A D
      rw [hD] at hs
      rcases hs with h | h
      · exact hproper (Finset.Subset.antisymm hsub h)
      · obtain ⟨x, hx⟩ := hn
        exact Finset.disjoint_left.mp h (hsub hx) hx
    · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hb
      rw [← hx, Finset.card_singleton] at hsize
      omega
  have hc : ∀ C ∈ liftHierarchy A H, Compatible C B := by
    intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hC
      exact compatible_pull_subset_block A B hsub D
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
      exact compatible_singleton x B
  refine ⟨insert B (liftHierarchy A H), ?_, by rw [Finset.card_insert_of_notMem hfresh, hcard]⟩
  refine ⟨⟨?_, Finset.mem_insert_of_mem hadm.1.2.1, fun x =>
    Finset.mem_insert_of_mem (hadm.1.2.2 x)⟩, ?_, ?_⟩
  · intro C hC D hD
    rcases Finset.mem_insert.mp hC with rfl | hC
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · exact compatible_refl _
      · exact compatible_symm (hc _ hD)
    · rcases Finset.mem_insert.mp hD with hDB | hD
      · rw [hDB]
        exact hc _ hC
      · exact hadm.1.1 _ hC _ hD
  · intro he
    rcases Finset.mem_insert.mp he with he | he
    · exact hn.ne_empty he.symm
    · exact hadm.2.1 he
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact hB
    · exact hadm.2.2 _ hC

theorem legal_run_hierarchy {F : Finset (Finset α)} {k d : ℕ}
    (run : LegalRun F k d) :
    ∃ H, Admissible F H ∧ H.card = Fintype.card α + k + d := by
  induction run with
  | stop F single =>
    obtain ⟨H, hh, hc⟩ := greedy_run_optimal (.stop F single)
    exact ⟨H, hh.1, hc⟩
  | minimal F A hA _ ih =>
    obtain ⟨H, hh, hc⟩ := ih
    obtain ⟨hadm, _, hcard⟩ := lift_admissible F A hA H hh
    have h := quotient_card A
    exact ⟨_, hadm, by omega⟩
  | skip F A hA size skip _ ih =>
    obtain ⟨H, hh, hc⟩ := ih
    obtain ⟨K, hadm, hcard⟩ := skipped_lift F A hA size skip H hh
    have h := quotient_card A
    exact ⟨K, hadm, by omega⟩

theorem legal_run_deficit {F : Finset (Finset α)} {k d g : ℕ}
    (run : LegalRun F k d) (greedy : GreedyRun F g) :
    k + d ≤ g ∧ (k = g ↔ d = 0) := by
  obtain ⟨H, hh, hc⟩ := legal_run_hierarchy run
  obtain ⟨K, hk, hj⟩ := greedy_run_optimal greedy
  have hle := hk.2 H hh
  refine ⟨by omega, fun _ => by omega, ?_⟩
  rintro rfl
  exact greedy_lengths_equal (legal_zero.mp run) greedy

end SoftCluster
