module

public import AnomalyScore.Exact
public import AnomalyScore.Algebra

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

variable {V E : Type*} {N : RootedNetwork V E X}

/-- `lem:side` A strict winner has both alternatives on the same open side of one third. -/
theorem winning_sides {p q u : ℝ} (hs : p + q + u = 1) :
    centeredSquare q < centeredSquare p ∧ centeredSquare u < centeredSquare p ↔
      (q < 1 / 3 ∧ u < 1 / 3) ∨ (1 / 3 < q ∧ 1 / 3 < u) := by
  unfold centeredSquare
  rw [sq_lt_sq, sq_lt_sq]
  have he : (3 * p - 1) + (3 * q - 1) + (3 * u - 1) = 0 := by linarith
  constructor
  · intro h
    by_cases h₀ : 0 ≤ 3 * p - 1
    · rw [abs_of_nonneg h₀] at h
      exact .inl ⟨by linarith [(abs_lt.mp h.2).1], by linarith [(abs_lt.mp h.1).1]⟩
    · rw [abs_of_neg (not_le.mp h₀)] at h
      exact .inr ⟨by linarith [(abs_lt.mp h.2).2], by linarith [(abs_lt.mp h.1).2]⟩
  · rintro (⟨hq,hu⟩ | ⟨hq,hu⟩)
    · rw [abs_of_pos (show 0 < 3 * p - 1 by linarith)]
      constructor <;> apply abs_lt.mpr <;> constructor <;> linarith
    · rw [abs_of_neg (show 3 * p - 1 < 0 by linarith)]
      constructor <;> apply abs_lt.mpr <;> constructor <;> linarith

/-- `lem:side` The scalar rule applies to normalized quartet tables. -/
theorem winning_iff {p : QuartetTree X → ℝ} {s t u : QuartetTree X}
    (hn : t ≠ u) (ha : s.alternatives = {t,u})
    (hp : ∑ v ∈ treesOn s.taxa, p v = 1) :
    Winner (square p) s ↔
      (p t < 1 / 3 ∧ p u < 1 / 3) ∨ (1 / 3 < p t ∧ 1 / 3 < p u) := by
  rw [sum_treesOn p hn ha] at hp
  simp only [Winner, ha, forall_mem_insert, mem_singleton, forall_eq, square]
  exact winning_sides hp

/-- `lem:strict` Nonuniformity on a cut line separates the distinguished entry. -/
theorem strict_cut {p : QuartetTree X → ℝ} {s : QuartetTree X}
    (hp : ∑ v ∈ treesOn s.taxa, p v = 1) (hl : LineNull p s)
    (hu : ¬ IsUniformOn p s.taxa) {t : QuartetTree X} (ht : t ∈ s.alternatives) :
    p s + 2 * p t = 1 ∧ p s ≠ p t ∧ p t ≠ 1/3 := by
  have hs : p s + 2 * p t = 1 := by
    rw [← add_sum_erase _ _ (mem_treesOn.mpr rfl : s ∈ treesOn s.taxa), ← s.alternatives_eq,
      sum_congr rfl (fun i hi => hl i hi t ht), sum_const, s.card_alternatives] at hp
    simpa [nsmul_eq_mul] using hp
  have hne : p t ≠ 1 / 3 := by
    intro h
    apply hu
    intro v hv
    by_cases he : v = s
    · rw [he]
      linarith
    exact (hl v (QuartetTree.mem_alternatives.mpr ⟨mem_treesOn.mp hv,he⟩) t ht).trans h
  exact ⟨hs, fun he => hne (by linarith), hne⟩

/-- `lem:strict` The generic line conditions give a strict score winner on each induced cut. -/
theorem induced_winner (hN : N.IsPhylogenetic) {p : QuartetTree X → ℝ}
    (hp : ∀ s : QuartetTree X, ∑ v ∈ treesOn s.taxa, p v = 1)
    (hf : CutLineForward N p) (hc : CutLineConverse N p)
    (s : QuartetTree X) (hs : InducedCutSplit N s) : Winner (square p) s := by
  intro t ht
  have hu := hc.star _ s.card_taxa (not_hasTrivialFourBlob_of_inducedCutSplit hN hs)
  obtain ⟨he,hn,_⟩ := strict_cut (hp s) (hf.line s hs) hu ht
  have hg := centered_square_gap he
  have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
  unfold square
  linarith

/-- `thm:population` Cut exchangeability and strict preference imply a network-wide resolution. -/
theorem square_optimal (hN : N.IsPhylogenetic) {p : QuartetTree X → ℝ}
    (hwin : ∀ s, Displays (treeOfBlobs N) s → Winner (square p) s)
    (he : CutExchangeable N p) (T : Finset (Finset X)) (ht : Optimal p T) :
    IsResolutionOf T (treeOfBlobs N) := by
  refine ⟨ht.1,theorem3_1 hN (square p) (fun _ => sq_nonneg _) hwin ?_ ht.1 ht.2⟩
  intro s s' a a' ha ha' hst hcut
  exact congrArg centeredSquare (he s s' a a' ha ha' hst hcut)

/-- `thm:population` A maximum of the population objective exists. -/
theorem exists_optimal [Nonempty X] (hN : N.IsPhylogenetic) (p : QuartetTree X → ℝ) :
    ∃ T, Optimal p T := by
  classical
  let F := univ.filter (fun T : Finset (Finset X) => IsUnrootedTree T)
  have h : F.Nonempty := ⟨_, mem_filter.mpr ⟨mem_univ _,treeOfBlobs_isUnrootedTree hN⟩⟩
  obtain ⟨T,hT,hm⟩ := exists_max_image F (quartetSupport (square p)) h
  exact ⟨_,(mem_filter.mp hT).2,fun T' hT' => hm _ (mem_filter.mpr ⟨mem_univ _,hT'⟩)⟩

end AnomalyScore
