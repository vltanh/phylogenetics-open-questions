module

public import Phylogenetics.MSC.History

/-!
# Unverified research checkpoint: one finite edge, all other edges absorbed

This source is preserved for continuation after workspace loss. It has not
been compiled or axiom-audited. No identifiability theorem is claimed here.

The definitions use the actual Kingman transition and absorption kernels.
The candidate support proof is a structural induction over the same forest
recursion as the multispecies coalescent. The limit theorem connecting this
recursion to finite positive MSC lengths is still to be supplied.
-/

@[expose] public noncomputable section

namespace CladeLengths

open Phylogenetics Finset Filter Topology

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- One finite population; every other population is run to absorption. -/
def axisKernel (e : Finset X) (t : ℝ) (A : Finset X) :
    Matrix (Finset (Finset X)) (Finset (Finset X)) ℝ :=
  if A = e then kingmanTransition t else kingmanAbsorption

/-- The same forest recursion as `Phylogenetics.forestDist`. -/
def axisForestDist (H : Finset (Finset X)) (e : Finset X) (t : ℝ)
    (A : Finset X) (G : Finset (Finset X)) : ℝ :=
  ∑ f : childClusters H A → Finset (Finset X),
    (∏ B : childClusters H A, axisForestDist H e t B (f B)) *
      axisKernel e t A (univ.sup f ∪ sampledForest id A) G
termination_by #A
decreasing_by exact card_lt_card (mem_filter.1 B.2).2.1

/-- Concrete edge lengths approaching the one-edge boundary. -/
def axisLength (e : Finset X) (t u : ℝ) (A : Finset X) : ℝ :=
  if A = e then t else u

lemma absorption_support {F G : Finset (Finset X)} (hF : IsForest F)
    (h : kingmanAbsorption F G ≠ 0) :
    IsForest G ∧ F ⊆ G ∧ lineages G = lineages F := by
  rw [kingmanAbsorption_apply hF] at h
  split_ifs at h with h0 hGF h1
  · subst hGF
    exact ⟨hF, subset_rfl, rfl⟩
  · exact absurd rfl h
  · obtain ⟨h1, h2, h3, -⟩ := jumpMatrix_pow_support hF h
    exact ⟨h1, h2, h3⟩
  · exact absurd rfl h

lemma axisKernel_support {e A : Finset X} {t : ℝ}
    {F G : Finset (Finset X)} (hF : IsForest F)
    (h : axisKernel e t A F G ≠ 0) :
    IsForest G ∧ F ⊆ G ∧ lineages G = lineages F := by
  unfold axisKernel at h
  split_ifs at h
  · have hs := kingmanTransition_support hF h
    exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  · exact absorption_support hF h

lemma absorbed_root_mem {F G : Finset (Finset X)} (hF : IsForest F)
    (hFne : (lineages F).Nonempty) (h : kingmanAbsorption F G ≠ 0) :
    lineages F ∈ G := by
  have hs := absorption_support hF h
  have hk : #(roots G) = 1 := by
    rw [kingmanAbsorption_apply hF] at h
    split_ifs at h with h0 hGF h1
    · have : roots F = ∅ := card_eq_zero.mp h0
      have : lineages F = ∅ := by rw [← lineages_roots, this]; simp [lineages]
      exact False.elim (hFne.ne_empty this)
    · exact False.elim (h rfl)
    · exact h1
    · exact False.elim (h rfl)
  rw [← hs.2.2]
  exact lineages_mem_of_card_roots_eq_one hk

/-- Candidate support proof: every supported boundary forest has all earlier
species clades except the single distinguished edge. Compilation is pending. -/
theorem axisForestDist_support {H : Finset (Finset X)} (hH : IsHierarchy H)
    (e : Finset X) (t : ℝ) {A : Finset X} (hA : A ∈ H)
    {G : Finset (Finset X)} (hG : axisForestDist H e t A G ≠ 0) :
    IsForest G ∧ sampledForest id A ⊆ G ∧ lineages G = A ∧
      ∀ C ∈ H, C ⊆ A → C ≠ e → C ∈ G := by
  induction A using Finset.strongInduction generalizing G with
  | H A ih =>
  rw [axisForestDist] at hG
  obtain ⟨f, -, hf⟩ := exists_ne_zero_of_sum_ne_zero hG
  have hprod := left_ne_zero_of_mul hf
  have hfB : ∀ B : childClusters H A,
      IsForest (f B) ∧ sampledForest id B ⊆ f B ∧ lineages (f B) = (B : Finset X) ∧
        ∀ C ∈ H, C ⊆ B → C ≠ e → C ∈ f B := by
    intro B
    have hBmem := mem_childClusters.1 B.2
    exact ih B hBmem.2.1 hBmem.1 (prod_ne_zero_iff.1 hprod B (mem_univ _))
  have hfB' : ∀ B : childClusters H A,
      IsForest (f B) ∧ lineages (f B) = univ.filter (fun l => id l ∈ (B : Finset X)) := by
    intro B
    simpa using ⟨(hfB B).1, (hfB B).2.2.1⟩
  obtain ⟨hF, hSF, hLF⟩ := hH.isForest_entering f hfB'
  have hLF' : lineages (univ.sup f ∪ sampledForest id A) = A := by simpa using hLF
  have hk := right_ne_zero_of_mul hf
  obtain ⟨hG1, hG2, hG3⟩ := axisKernel_support hF hk
  refine ⟨hG1, hSF.trans hG2, hG3.trans hLF', ?_⟩
  intro C hC hCA hCe
  rcases hCA.eq_or_ssubset with rfl | hCA
  · have hk' : kingmanAbsorption (univ.sup f ∪ sampledForest id A) G ≠ 0 := by
      simpa [axisKernel, hCe] using hk
    have hn : (lineages (univ.sup f ∪ sampledForest id A)).Nonempty := by
      rw [hLF']; exact hH.2.2.1 A hA
    simpa [hLF'] using absorbed_root_mem hF hn hk'
  · obtain ⟨B, hB, hCB⟩ := hH.exists_mem_childClusters_superset hC hCA
    have hc : C ∈ f ⟨B, hB⟩ := (hfB ⟨B, hB⟩).2.2.2 C hC hCB hCe
    exact hG2 (mem_union_left _ (Finset.mem_sup.2 ⟨⟨B, hB⟩, mem_univ _, hc⟩))

end CladeLengths
