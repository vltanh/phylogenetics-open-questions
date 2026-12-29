module

public import SharedClusters.Readiness

@[expose] public section
namespace SharedClusters

noncomputable section

open Finset

open UniformLength
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]
    {H P A : Finset (Finset X)} {U : Finset X}

theorem remove_pending (hp : BlockPartition H P) (ha : Minimal H P A) :
    pending H (mergeBlocks P A) = (pending H P).erase (blockUnion A) := by
  ext U
  simp only [pending,mem_filter,mem_erase]
  constructor
  · rintro ⟨hu,hn⟩
    refine ⟨fun he => hn ⟨_,mem_insert_self _ _,he.le⟩,hu,?_⟩
    rintro ⟨B,hb,h⟩
    by_cases h' : B ∈ A
    · exact hn ⟨_,mem_insert_self _ _,h.trans (subset_blockUnion h')⟩
    · exact hn ⟨_,mem_insert_of_mem (mem_sdiff.mpr ⟨hb,h'⟩),h⟩
  · rintro ⟨hne,hu,hn⟩
    refine ⟨hu,?_⟩
    rintro ⟨B,hb,h⟩
    rcases mem_insert.mp hb with rfl|hb
    · exact hne (minimal_strong hp ha (shell_strong (branching_shell hu)) hn h)
    · exact hn ⟨B,(mem_sdiff.mp hb).1,h⟩

theorem pending_charge (hp : BlockPartition H P) (ha : Minimal H P A)
    (f : Finset (Finset X) → ℕ) (hf : ∀ A, A.card = 2 → f A = 0) :
    (∑ U ∈ pending H P, f (regions H U)) =
      f A + ∑ U ∈ pending H (mergeBlocks P A), f (regions H U) := by
  rw [remove_pending hp ha]
  by_cases h : blockUnion A ∈ branching H
  · have he := whole_is_regions hp ha h
    have hu : blockUnion A ∈ pending H P :=
      mem_filter.mpr ⟨h,union_unresolved hp ha.1.1 ha.1.2.1⟩
    conv_rhs => lhs; rw [he]
    exact (add_sum_erase _ _ hu).symm
  have hn : blockUnion A ∉ pending H P := fun hu => h (mem_filter.mp hu).1
  have hc : A.card = 2 := by
    rcases (minimal_iff_ready hp).mp ha with ⟨B,_,C,_,hne,_,rfl⟩|⟨U,hu,rfl,_⟩
    · simp [hne]
    · exact False.elim (h (by rw [regions_cover]; exact hu))
  rw [hf A hc,zero_add,erase_eq_of_notMem hn]

theorem terminal_partition (hp : BlockPartition H P) (hc : P.card ≤ 1) [Nonempty X] :
    P = {univ} := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx : x ∈ P.biUnion id := hp.2.2.1.symm ▸ mem_univ _
  obtain ⟨B,hb,_⟩ := mem_biUnion.mp hx
  have h : P = {B} := by
    ext C
    exact ⟨fun hC => mem_singleton.mpr (card_le_one.mp hc C hC B hb),
      fun hC => (mem_singleton.mp hC).symm ▸ hb⟩
  have h' := hp.2.2.1
  simp [h] at h'
  exact h'.symm ▸ h

theorem pending_empty (H : Finset (Finset X)) :
    pending H {univ} = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨U,hu⟩
  exact (mem_filter.mp hu).2 ⟨univ,mem_singleton_self _,subset_univ _⟩

theorem trace_profile [Nonempty X] (hp : BlockPartition H P) {T : List (Finset (Finset X))}
    (ht : Trace (Minimal H) P T) (f : Finset (Finset X) → ℕ)
    (hf : ∀ A, A.card = 2 → f A = 0) :
    (T.map f).sum = ∑ U ∈ pending H P, f (regions H U) := by
  induction T generalizing P with
  | nil =>
    rw [terminal_partition hp ht]
    simp [pending_empty]
  | cons A T ih =>
    obtain ⟨ha,ht⟩ := ht
    rw [pending_charge hp ha f hf,List.map_cons,List.sum_cons,ih (merge_partition hp ha.1) ht]

theorem excess_step (hp : BlockPartition H P) (ha : Minimal H P A) :
    excess H P = (A.card - 2) + excess H (mergeBlocks P A) := by
  exact pending_charge hp ha (fun B => B.card - 2) (by intro B hb; simp [hb])

theorem terminal_formula [Nonempty X] (S : PartitionState H) {m : ℕ}
    (ht : TerminalRun (MinimalMove H) S m) : S.1.card = 1 + m + excess H S.1 := by
  induction m generalizing S with
  | zero =>
    rw [terminal_partition S.2 ((terminal_iff_small S).mp ht)]
    simp [excess,pending_empty]
  | succ m ih =>
    obtain ⟨Q,⟨A,ha,hq⟩,ht⟩ := ht
    have h := ih Q ht
    rw [hq] at h
    have hcard := merge_card S.2 ha.1.1 ha.1.2.1
    have hmin := ha.1.2.1
    rw [excess_step S.2 ha]
    omega

theorem legal_step_cost [Nonempty X] (hp : BlockPartition H P) (ha : Legal H P A) :
    (mergeBlocks P A).card + 1 + excess H P ≤ P.card + excess H (mergeBlocks P A) ∧
      ((mergeBlocks P A).card + 1 + excess H P = P.card + excess H (mergeBlocks P A) →
        Minimal H P A) := by
  let S : PartitionState H := ⟨P,hp⟩
  let Q : PartitionState H := ⟨mergeBlocks P A,merge_partition hp ha⟩
  obtain ⟨k,hk,ht⟩ := legal_move_refines (P := S) (Q := Q) ⟨A,ha,rfl⟩
  obtain ⟨m,hm⟩ := minimal_run_exists Q
  have h := terminal_formula Q hm
  have h' := terminal_formula S (steps_append_terminal (MinimalMove H) ht hm)
  change (mergeBlocks P A).card = 1 + m + excess H (mergeBlocks P A) at h
  change P.card = 1 + (k + m) + excess H P at h'
  refine ⟨by omega,fun he => ?_⟩
  have hk' : k = 1 := by omega
  subst k
  obtain ⟨R,⟨B,hb,hr⟩,hr'⟩ := ht
  change R = Q at hr'
  subst R
  change mergeBlocks P A = mergeBlocks P B at hr
  have hx : blockUnion A ∈ mergeBlocks P B := hr ▸ mem_insert_self _ _
  rcases mem_insert.mp hx with hx|hx
  · exact (blockUnion_injective hp ha.1 hb.1.1 hx).symm ▸ hb
  · exact False.elim (blockUnion_not_mem hp ha.1 ha.2.1 (mem_sdiff.mp hx).1)

theorem trace_optimum [Nonempty X] (hp : BlockPartition H P) {T : List (Finset (Finset X))}
    (ht : Trace (Legal H) P T) :
    1 + T.length + excess H P ≤ P.card ∧
      (1 + T.length + excess H P = P.card ↔ Trace (Minimal H) P T) := by
  induction T generalizing P with
  | nil =>
    rw [terminal_partition hp ht]
    simp [excess,pending_empty,Trace]
  | cons A T ih =>
    obtain ⟨ha,ht⟩ := ht
    obtain ⟨hle,hiff⟩ := ih (merge_partition hp ha) ht
    obtain ⟨hle',hmin⟩ := legal_step_cost hp ha
    rw [List.length_cons,Trace,← hiff]
    refine ⟨by omega,fun h => ⟨hmin (by omega),by omega⟩,?_⟩
    rintro ⟨hm,he⟩
    have hcard := merge_card hp ha.1 ha.2.1
    have hsize := ha.2.1
    rw [excess_step hp hm]
    omega

theorem initial_pending (H : Finset (Finset X)) :
    pending H (univ.image (fun x : X => ({x} : Finset X))) = branching H := by
  apply filter_true_of_mem
  intro U hu
  rintro ⟨B,hb,h⟩
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  have hle := card_le_card h
  rw [card_singleton] at hle
  have h' : (regions H U).card ≤ U.card := card_image_le
  have h'' := many_regions hu
  omega

theorem initial_optimum [Nonempty X] (H : Finset (Finset X)) {n : ℕ}
    (ht : TerminalRun (MinimumCardMove H) ⟨_,initial_partition H⟩ n) :
    Fintype.card X = 1 + n + ∑ U ∈ branching H, ((regions H U).card - 2) := by
  have h := terminal_formula _ (minimum_card_run_minimal _ ht)
  simpa [excess,initial_pending,card_image_of_injective _ singleton_injective] using h

end

end SharedClusters
