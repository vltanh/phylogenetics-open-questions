module

public import ClusterCuts.QuotientGeneralDefs
public import ClusterCuts.QuotientCriterion

public noncomputable section

namespace ClusterCuts

open Finset
open scoped Classical

theorem same_block_of_common_vertex {I V : Type*} (B : I → Finset V)
    (disj : Pairwise (fun i j => Disjoint (B i) (B j))) {i j : I} {x : V}
    (hi : x ∈ B i) (hj : x ∈ B j) : i = j := by
  by_contra hn
  exact disjoint_left.mp (disj hn) hi hj

theorem family_subset_iff {I V : Type*} [DecidableEq V] (B : I → Finset V)
    (hne : ∀ i, (B i).Nonempty) (disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (A S : Finset I) : A.biUnion B ⊆ S.biUnion B ↔ A ⊆ S := by
  constructor
  · intro h i hi
    obtain ⟨x,hx⟩ := hne i
    obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp (h (mem_biUnion.mpr ⟨i,hi,hx⟩))
    rwa [same_block_of_common_vertex B disj hx hx']
  · exact biUnion_subset_biUnion_of_subset_left B

theorem proper_family_iff {I V : Type*} [DecidableEq V] (B : I → Finset V)
    (hne : ∀ i, (B i).Nonempty) (disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (S A : Finset I) : ProperSide (S.biUnion B) (A.biUnion B) ↔ ProperSide S A := by
  simp only [ProperSide, Finset.ssubset_def, family_subset_iff B hne disj, biUnion_nonempty]
  exact and_congr_left' ⟨fun ⟨i, hi, _⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi, hne i⟩⟩

theorem family_sdiff {I V : Type*} [DecidableEq I] [DecidableEq V] (B : I → Finset V)
    (disj : Pairwise (fun i j => Disjoint (B i) (B j))) (S A : Finset I) :
    (S \ A).biUnion B = S.biUnion B \ A.biUnion B := by
  ext x
  rw [mem_sdiff, mem_biUnion, mem_biUnion, mem_biUnion]
  constructor
  · rintro ⟨i, hi, hx⟩
    obtain ⟨hs, ha⟩ := mem_sdiff.mp hi
    refine ⟨⟨i, hs, hx⟩, ?_⟩
    rintro ⟨j,hj,hx'⟩
    exact ha ((same_block_of_common_vertex B disj hx hx').symm ▸ hj)
  · rintro ⟨⟨i, hi, hx⟩, hn⟩
    exact ⟨i, mem_sdiff.mpr ⟨hi, fun h => hn ⟨i, h, hx⟩⟩, hx⟩

theorem cutWeight_family {I V : Type*} [DecidableEq I] [DecidableEq V] (B : I → Finset V)
    (disj : Pairwise (fun i j => Disjoint (B i) (B j))) (w : V → V → ℝ) (S A : Finset I) :
    cutWeight w (S.biUnion B) (A.biUnion B) = cutWeight (betweenBlocks B w) S A := by
  have hs (T : Finset I) : (T : Set I).PairwiseDisjoint B := fun _ _ _ _ h => disj h
  unfold cutWeight betweenBlocks
  rw [← family_sdiff B disj, sum_biUnion (hs A)]
  apply sum_congr rfl
  intro i _
  simp_rw [sum_biUnion (hs (S \ A))]
  rw [sum_comm]

theorem cheap_cut_family {I V : Type*} [DecidableEq V] (B : I → Finset V)
    (hne : ∀ i, (B i).Nonempty) (disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (S : Finset I) (A : Finset V) (t : ℝ)
    (inside : ∀ i ∈ S, Robust w t (B i))
    (ha : ProperSide (S.biUnion B) A) (cheap : cutWeight w (S.biUnion B) A ≤ t) :
    ∃ T, ProperSide S T ∧ A = T.biUnion B := by
  let T := S.filter (fun i => B i ⊆ A)
  have he : A = T.biUnion B := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp (ha.2.1 hx)
      refine mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi, ?_⟩, hxi⟩
      by_contra hn
      have hsub : B i ⊆ S.biUnion B := fun _ hy => mem_biUnion.mpr ⟨i,hi,hy⟩
      have hproper : ProperSide (B i) (B i ∩ A) :=
        ⟨⟨x, mem_inter.mpr ⟨hxi, hx⟩⟩, inter_subset_left,
          fun h => hn (h.trans inter_subset_right)⟩
      exact (inside i hi _ hproper).not_ge ((cutWeight_restrict w hw hsub A).trans cheap)
    · exact biUnion_subset.mpr (fun _ hi => (mem_filter.mp hi).2)
  exact ⟨T, (proper_family_iff B hne disj S T).mp (he ▸ ha), he⟩

theorem family_threshold {I V : Type*} [DecidableEq V] (B : I → Finset V)
    (disj : Pairwise (fun i j => Disjoint (B i) (B j))) (threshold : ℕ → ℝ) (S : Finset I) :
    threshold (S.biUnion B).card = blockThreshold B threshold S := by
  have h : (S : Set I).PairwiseDisjoint B := fun _ _ _ _ h => disj h
  rw [card_biUnion h]
  rfl

theorem project_family_run {I V : Type*} [DecidableEq I] [DecidableEq V] (B : I → Finset V)
    (hne : ∀ i, (B i).Nonempty) (disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (w : V → V → ℝ) (threshold : ℕ → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (S : Finset I)
    (inside : ∀ T ⊆ S, ∀ i ∈ T, Robust w (blockThreshold B threshold T) (B i))
    (output : Finset (Finset V)) (run : RefinesByMinCut w threshold (S.biUnion B) output) :
    ∃ P, QuotientRun (betweenBlocks B w) (blockThreshold B threshold) S P ∧
      output = P.image (fun T => T.biUnion B) := by
  induction S using Finset.strongInductionOn generalizing output with
  | _ S ih =>
    cases run with
    | stop _ h =>
      refine ⟨{S}, .stop S ?_, (image_singleton ..).symm⟩
      intro A ha
      simpa only [family_threshold B disj threshold S, cutWeight_family B disj] using
        h _ ((proper_family_iff B hne disj S A).mpr ha)
    | split _ A L R side cheap minimal left right =>
      rw [family_threshold B disj threshold S] at cheap
      obtain ⟨T, ht, rfl⟩ := cheap_cut_family B hne disj w hw S A _
        (inside S (Subset.refl _)) side cheap
      rw [← family_sdiff B disj] at right
      obtain ⟨P, hP, rfl⟩ := ih T ht.2
        (fun U hu => inside U (hu.trans ht.2.1)) L left
      obtain ⟨Q, hQ, rfl⟩ := ih (S \ T) (sdiff_ssubset ht.2.1 ht.1)
        (fun U hu => inside U (hu.trans sdiff_subset)) R right
      rw [cutWeight_family B disj] at cheap
      refine ⟨P ∪ Q, .split S T P Q ht cheap ?_ hP hQ, (image_union ..).symm⟩
      intro U hu
      simpa only [cutWeight_family B disj] using
        minimal _ ((proper_family_iff B hne disj S U).mpr hu)

theorem lift_family_run {I V : Type*} [DecidableEq I] [DecidableEq V] (B : I → Finset V)
    (hne : ∀ i, (B i).Nonempty) (disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (w : V → V → ℝ) (threshold : ℕ → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (S : Finset I)
    (inside : ∀ T ⊆ S, ∀ i ∈ T, Robust w (blockThreshold B threshold T) (B i))
    (P : Finset (Finset I)) (run : QuotientRun (betweenBlocks B w) (blockThreshold B threshold) S P) :
    RefinesByMinCut w threshold (S.biUnion B) (P.image (fun T => T.biUnion B)) := by
  induction run with
  | stop S h =>
    rw [image_singleton]
    apply RefinesByMinCut.stop
    rw [family_threshold B disj threshold S]
    intro A ha
    by_contra! cheap
    obtain ⟨T, ht, rfl⟩ := cheap_cut_family B hne disj w hw S A _
      (inside S (Subset.refl _)) ha cheap
    rw [cutWeight_family B disj] at cheap
    exact (h T ht).not_ge cheap
  | split S A L R side cheap minimal _ _ left right =>
    rw [image_union]
    have hl := left (fun U hu => inside U (hu.trans side.2.1))
    have hr := right (fun U hu => inside U (hu.trans sdiff_subset))
    rw [family_sdiff B disj] at hr
    rw [← cutWeight_family B disj] at cheap
    refine .split _ _ _ _ ((proper_family_iff B hne disj S A).mpr side)
      (by rwa [family_threshold B disj threshold S]) ?_ hl hr
    intro U hu
    by_contra! hlt
    obtain ⟨T, ht, rfl⟩ := cheap_cut_family B hne disj w hw S U _
      (inside S (Subset.refl _)) hu (hlt.le.trans cheap)
    rw [cutWeight_family B disj, cutWeight_family B disj] at hlt
    exact hlt.not_ge (minimal T ht)

/-- **Proposition 1** (`prop:quotient`). The possible outputs are precisely
the unions represented by quotient runs with the original size thresholds. -/
theorem family_run_equivalence {I V : Type*} [DecidableEq I] [DecidableEq V] (B : I → Finset V)
    (hne : ∀ i, (B i).Nonempty) (disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (w : V → V → ℝ) (threshold : ℕ → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (S : Finset I)
    (inside : ∀ T ⊆ S, ∀ i ∈ T, Robust w (blockThreshold B threshold T) (B i))
    (output : Finset (Finset V)) :
    RefinesByMinCut w threshold (S.biUnion B) output ↔
      ∃ P, QuotientRun (betweenBlocks B w) (blockThreshold B threshold) S P ∧
        output = P.image (fun T => T.biUnion B) := by
  constructor
  · exact project_family_run B hne disj w threshold hw S inside output
  · rintro ⟨P, hP, rfl⟩
    exact lift_family_run B hne disj w threshold hw S inside P hP

theorem quotient_run_by_size {I : Type*} [DecidableEq I]
    (w : I → I → ℝ) (threshold : ℕ → ℝ) (S : Finset I) (P : Finset (Finset I)) :
    QuotientRun w (fun T => threshold T.card) S P ↔ RefinesByMinCut w threshold S P := by
  constructor <;> intro h <;> induction h with
  | stop S robust => exact .stop S robust
  | split S A L R side cheap minimal _ _ left right =>
    exact .split S A L R side cheap minimal left right

/-- At a constant threshold the induced cut criterion applies to arbitrary
nonempty disjoint blocks, including blocks of unequal sizes. -/
theorem constant_family_iff {I V : Type*} [DecidableEq I] [DecidableEq V] (B : I → Finset V)
    (hne : ∀ i, (B i).Nonempty) (disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (w : V → V → ℝ) (k : ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (S : Finset I) (hs : S.Nonempty) (inside : ∀ i ∈ S, Robust w k (B i))
    (output : Finset (Finset V))
    (run : RefinesByMinCut w (fun _ => k) (S.biUnion B) output) :
    output = S.image B ↔ ∀ T ⊆ S, 2 ≤ T.card →
      ∃ A, ProperSide T A ∧ cutWeight (betweenBlocks B w) T A ≤ k := by
  obtain ⟨P, hP, rfl⟩ := project_family_run B hne disj w (fun _ => k) hw S
    (fun _ h i hi => inside i (h hi)) output run
  have hq := (quotient_run_by_size _ (fun _ => k) S P).mp hP
  have hi : ∀ i j, 0 ≤ betweenBlocks B w i j :=
    fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hw _ _))
  have hinj : Function.Injective (fun T : Finset I => T.biUnion B) := by
    intro T U ht
    exact Subset.antisymm ((family_subset_iff B hne disj T U).mp ht.subset)
      ((family_subset_iff B hne disj U T).mp ht.symm.subset)
  have hl : S.image B = (S.image (fun i => ({i} : Finset I))).image (fun T => T.biUnion B) := by
    rw [image_image]
    simp [Function.comp_def]
  rw [hl, image_inj hinj, constant_singleton_output_iff _ hi k S P hs hq]

end ClusterCuts
