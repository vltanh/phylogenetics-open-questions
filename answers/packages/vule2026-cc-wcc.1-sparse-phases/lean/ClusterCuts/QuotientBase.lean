module

public import ClusterCuts.BlockDefs

public noncomputable section

namespace ClusterCuts

open Finset
open scoped Classical

theorem minCut_exists {V : Type*} [DecidableEq V] (w : V → V → ℝ) (threshold : ℕ → ℝ)
    (S : Finset V) : ∃ output, RefinesByMinCut w threshold S output := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases stop : Robust w (threshold S.card) S
    · exact ⟨{S}, .stop S stop⟩
    unfold Robust at stop
    push Not at stop
    obtain ⟨B, hb, cheap⟩ := stop
    let F := S.powerset.filter (ProperSide S)
    have mem (A : Finset V) (ha : ProperSide S A) : A ∈ F :=
      mem_filter.mpr ⟨mem_powerset.mpr ha.2.1, ha⟩
    obtain ⟨A, ha, hmin⟩ := exists_min_image F (cutWeight w S) ⟨B, mem B hb⟩
    have side := (mem_filter.mp ha).2
    obtain ⟨L, hl⟩ := ih A side.2
    obtain ⟨R, hr⟩ := ih (S \ A) (sdiff_ssubset side.2.1 side.1)
    exact ⟨L ∪ R, .split S A L R side ((hmin B (mem B hb)).trans cheap)
      (fun T ht => hmin T (mem T ht)) hl hr⟩

theorem RefinesByMinCut.member_robust {V : Type*} [DecidableEq V]
    {w : V → V → ℝ} {threshold : ℕ → ℝ} {S : Finset V} {output : Finset (Finset V)}
    (run : RefinesByMinCut w threshold S output) {U : Finset V} (hu : U ∈ output) :
    U ⊆ S ∧ Robust w (threshold U.card) U := by
  induction run with
  | stop S stop =>
    obtain rfl := mem_singleton.mp hu
    exact ⟨Subset.refl _, stop⟩
  | split S A L R side _ _ _ _ ihL ihR =>
    rcases mem_union.mp hu with hl | hr
    · obtain ⟨h, r⟩ := ihL hl
      exact ⟨h.trans side.2.1, r⟩
    · obtain ⟨h, r⟩ := ihR hr
      exact ⟨h.trans sdiff_subset, r⟩

theorem cutWeight_restrict {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) {S T : Finset V} (ht : T ⊆ S) (A : Finset V) :
    cutWeight w T (T ∩ A) ≤ cutWeight w S A := by
  have h : T \ (T ∩ A) ⊆ S \ A := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨ht hx, fun ha => hn (mem_inter.mpr ⟨hx, ha⟩)⟩
  unfold cutWeight
  refine le_trans (sum_le_sum (g := fun u => ∑ v ∈ S \ A, w u v) ?_) ?_
  · exact fun u _ => sum_le_sum_of_subset_of_nonneg h (fun v _ _ => hw u v)
  · exact sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun u _ _ => sum_nonneg (fun v _ => hw u v))

theorem mem_group {K m : ℕ} {S : Finset (Fin K)} {x : Vertex K m} :
    x ∈ group m S ↔ x.1 ∈ S := by
  simp [group]

theorem mem_block {K m : ℕ} {i : Fin K} {x : Vertex K m} :
    x ∈ block m i ↔ x.1 = i := by
  simp [block, mem_group]

theorem card_group {K : ℕ} (m : ℕ) (S : Finset (Fin K)) :
    (group m S).card = S.card * m := by
  simp [group]

theorem card_block {K : ℕ} (m : ℕ) (i : Fin K) : (block m i).card = m := by
  simp [block, card_group]

theorem group_univ (K m : ℕ) : group m (univ : Finset (Fin K)) = univ := by
  exact univ_product_univ

theorem group_sdiff {K : ℕ} (m : ℕ) (S A : Finset (Fin K)) :
    group m (S \ A) = group m S \ group m A := by
  ext
  simp only [mem_sdiff, mem_group]

theorem group_subset_iff {K m : ℕ} (hm : 0 < m) (A B : Finset (Fin K)) :
    group m A ⊆ group m B ↔ A ⊆ B := by
  constructor
  · intro h i hi
    exact mem_group.mp (h (show (i, ⟨0,hm⟩) ∈ group m A from mem_group.mpr hi))
  · exact fun h _ hx => mem_group.mpr (h (mem_group.mp hx))

theorem group_injective {K m : ℕ} (hm : 0 < m) : Function.Injective (group (K := K) m) := by
  intro A B he
  apply Subset.antisymm
  · exact (group_subset_iff hm A B).mp he.subset
  · exact (group_subset_iff hm B A).mp he.symm.subset

theorem proper_group_iff {K m : ℕ} (hm : 0 < m) (S A : Finset (Fin K)) :
    ProperSide (group m S) (group m A) ↔ ProperSide S A := by
  simp only [ProperSide, Finset.ssubset_def, group_subset_iff hm, ← card_pos, card_group,
    Nat.mul_pos_iff_of_pos_right hm]

theorem planted_image (K m : ℕ) :
    plantedPartition K m = (univ.image (fun i : Fin K => ({i} : Finset (Fin K)))).image
      (group m) := by
  rw [image_image]
  unfold plantedPartition
  apply image_congr
  intro i _
  ext x
  simp [mem_group]

theorem cutWeight_group {K m : ℕ} (w : Vertex K m → Vertex K m → ℝ)
    (S A : Finset (Fin K)) :
    cutWeight w (group m S) (group m A) = cutWeight (interWeight w) S A := by
  unfold cutWeight
  rw [← group_sdiff]
  simp only [interWeight, block, group, sum_product, sum_singleton]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

/-- A qualifying cut cannot split a block whose internal cuts all exceed
the current threshold. Its index set consists of the blocks it contains. -/
theorem cheap_cut_group {K m : ℕ} (hm : 0 < m) (w : Vertex K m → Vertex K m → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (S : Finset (Fin K)) (A : Finset (Vertex K m)) (t : ℝ)
    (inside : ∀ i ∈ S, Robust w t (block m i))
    (ha : ProperSide (group m S) A) (cheap : cutWeight w (group m S) A ≤ t) :
    ∃ T, ProperSide S T ∧ A = group m T := by
  let T := S.filter (fun i => block m i ⊆ A)
  have he : A = group m T := by
    ext x
    rw [mem_group, show x.1 ∈ T ↔ x.1 ∈ S ∧ block m x.1 ⊆ A from mem_filter]
    constructor
    · intro hx
      have hs := mem_group.mp (ha.2.1 hx)
      refine ⟨hs, ?_⟩
      by_contra hn
      have hsub : block m x.1 ⊆ group m S := by
        intro y hy
        rw [mem_group, mem_block.mp hy]
        exact hs
      have hproper : ProperSide (block m x.1) (block m x.1 ∩ A) :=
        ⟨⟨x, mem_inter.mpr ⟨mem_block.mpr rfl, hx⟩⟩, inter_subset_left,
          fun h => hn (h.trans inter_subset_right)⟩
      exact (inside x.1 hs _ hproper).not_ge ((cutWeight_restrict w hw hsub A).trans cheap)
    · exact fun h => h.2 (mem_block.mpr rfl)
  exact ⟨T, (proper_group_iff hm S T).mp (he ▸ ha), he⟩

end ClusterCuts
