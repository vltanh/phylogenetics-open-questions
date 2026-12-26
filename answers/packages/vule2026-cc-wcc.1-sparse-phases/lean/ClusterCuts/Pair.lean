module

public import ClusterCuts.SBM

public noncomputable section

namespace ClusterCuts

open Finset Filter Experiment
open scoped Classical Topology

private theorem pair_univ (S : Finset (Fin 2)) (h : 2 ≤ S.card) : S = univ := by
  exact eq_univ_of_card S (le_antisymm (card_le_univ S) (by simpa using h))

private theorem pair_side {S A : Finset (Fin 2)} (h : ProperSide S A) : S = univ := by
  apply pair_univ
  have := card_pos.mpr h.1
  have := card_lt_card h.2
  omega

private theorem pair_cut {m : ℕ} (G : Finset (Vertex 2 m × Vertex 2 m))
    (A : Finset (Fin 2)) (h : ProperSide univ A) :
    cutWeight (interWeight (weightGraph G)) univ A = interWeight (weightGraph G) 0 1 := by
  have lt : A.card < 2 := by simpa using card_lt_card h.2
  obtain ⟨i, rfl⟩ := card_eq_one.mp (show A.card = 1 by have := card_pos.mpr h.1; omega)
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl
  · have sub : (univ : Finset (Fin 2)) \ {0} = {1} := by decide
    rw [cutWeight, sub, sum_singleton, sum_singleton]
  · have sub : (univ : Finset (Fin 2)) \ {1} = {0} := by decide
    rw [cutWeight, sub, sum_singleton, sum_singleton, inter_symm]

/-- When both planted blocks resist the local thresholds, every run recovers
the partition exactly when the cut between the blocks is eligible. -/
theorem pair_output_iff {m : ℕ} (hm : 0 < m) (G : Finset (Vertex 2 m × Vertex 2 m))
    (threshold : ℕ → ℝ)
    (inside : ∀ i : Fin 2, ∀ n : ℕ, 1 ≤ n → n ≤ 2 →
      Robust (weightGraph G) (threshold (n*m)) (block m i))
    (output : Finset (Finset (Vertex 2 m)))
    (run : RefinesByMinCut (weightGraph G) threshold univ output) :
    output = plantedPartition 2 m ↔ interWeight (weightGraph G) 0 1 ≤ threshold (2*m) := by
  have hne : (univ : Finset (Fin 2)).Nonempty := ⟨0, mem_univ _⟩
  have hi (S : Finset (Fin 2)) (i : Fin 2) (h : i ∈ S) :
      Robust (weightGraph G) (threshold (S.card*m)) (block m i) :=
    inside i S.card (card_pos.mpr ⟨i,h⟩) (by simpa using card_le_univ S)
  rw [← group_univ 2 m] at run
  obtain ⟨P, hP, rfl⟩ := project_quotient_run hm (weightGraph G) threshold (graph_nonneg G)
    hi univ output run
  have hereditary (S A T : Finset (Fin 2)) (ha : ProperSide S A)
      (cheap : cutWeight (interWeight (weightGraph G)) S A ≤ threshold (S.card*m))
      (_ht : T ⊆ S) (hp : ProperSide T (T ∩ A)) :
      cutWeight (interWeight (weightGraph G)) T (T ∩ A) ≤ threshold (T.card*m) := by
    rwa [(pair_side hp).trans (pair_side ha).symm, inter_eq_right.mpr ha.2.1]
  rw [planted_image, image_inj (group_injective hm),
    singleton_output_iff _ _ hereditary _ P hne hP]
  constructor
  · intro h
    obtain ⟨A, ha, cheap⟩ := h univ (subset_univ _) (by simp)
    rwa [pair_cut G A ha, card_univ, Fintype.card_fin] at cheap
  · intro cross S _ hs
    rw [pair_univ S hs]
    have ha : ProperSide (univ : Finset (Fin 2)) {0} := by unfold ProperSide; decide
    exact ⟨{0}, ha, by rwa [pair_cut G _ ha, card_univ, Fintype.card_fin]⟩

private theorem whp_transfer {X : ℕ → Type} [∀ m, DecidableEq (X m)]
    (E : Experiment X) (P Q : ∀ m, Finset (X m) → Prop) (z : ℝ)
    (same : E.whp (fun m G => P m G ↔ Q m G))
    (base : Tendsto (fun m => chance (E.pool m) (E.prob m) (Q m)) atTop (𝓝 z)) :
    Tendsto (fun m => chance (E.pool m) (E.prob m) (P m)) atTop (𝓝 z) := by
  unfold Experiment.whp at same
  have low := base.sub same
  have high := base.add same
  rw [sub_zero] at low
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  · filter_upwards [E.valid] with m hm
    apply sub_le_iff_le_add.mpr
    refine le_trans ?_ (chance_or_le _ _ hm (P m) (fun G => ¬ (P m G ↔ Q m G)))
    exact chance_mono _ _ hm _ _ (fun G _ h => or_iff_not_imp_left.mpr
      (fun hP he => hP (he.mpr h)))
  · filter_upwards [E.valid] with m hm
    refine le_trans ?_ (chance_or_le _ _ hm (Q m) (fun G => ¬ (P m G ↔ Q m G)))
    exact chance_mono _ _ hm _ _ (fun G _ h => or_iff_not_imp_left.mpr
      (fun hQ he => hQ (he.mp h)))

private theorem pair_event_phase
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (a : Fin 2 → ℝ) (b : Fin 2 → Fin 2 → ℝ)
    (strong : ∀ i, critical ≤ a i) (nonneg : ∀ i j, 0 ≤ b i j)
    (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C)
    (event : (m : ℕ) → Finset (Vertex 2 m × Vertex 2 m) → Prop)
    (criterion : ∀ᶠ m in atTop, ∀ G ⊆ allEdges 2 m,
      (∀ i : Fin 2, ∀ n : ℕ, 1 ≤ n → n ≤ 2 →
        Robust (weightGraph G) (threshold (n*m)) (block m i)) →
      (event m G ↔ interWeight (weightGraph G) 0 1 ≤ threshold (2*m))) :
    Tendsto (fun m => chance (allEdges 2 m) (blockChance a b) (event m)) atTop
      (𝓝 (if b 0 1 < c then 1 else if b 0 1 = c then 1 / 2 else 0)) := by
  have ha := fun i => ((c_pos.trans above).trans_le (strong i)).le
  refine whp_transfer (model a b ha nonneg) event
    (fun m G => interWeight (weightGraph G) 0 1 ≤ threshold (2*m)) _ ?_ ?_
  · exact (all_strong ha nonneg c critical C c_pos above root strong threshold bounded).mono
      criterion
  · exact inter_limit ha nonneg 0 1 (by decide) c c_pos (fun m => threshold (2*m))
      (threshold_multiple threshold c C bounded 2 (by decide))

/-- Recovery in the two-block model has a transition at the cross intensity c,
including when the within-block intensities equal the critical root. -/
theorem pair_phase
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (a : Fin 2 → ℝ) (b : Fin 2 → Fin 2 → ℝ)
    (strong : ∀ i, critical ≤ a i) (nonneg : ∀ i j, 0 ≤ b i j)
    (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => blockProbability m a b threshold) atTop
      (𝓝 (if b 0 1 < c then 1 else if b 0 1 = c then 1 / 2 else 0)) := by
  simp only [block_probability_sum]
  refine pair_event_phase c critical C c_pos above root a b strong nonneg threshold bounded
    (fun m G => RefinesByMinCut (weightGraph G) threshold univ (plantedPartition 2 m)) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm G _ inside
  constructor
  · intro run
    exact (pair_output_iff hm G threshold inside _ run).mp rfl
  · intro cross
    obtain ⟨P, run⟩ := minCut_exists (weightGraph G) threshold univ
    exact (pair_output_iff hm G threshold inside P run).mpr cross ▸ run

theorem pair_critical
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (a : Fin 2 → ℝ) (b : Fin 2 → Fin 2 → ℝ)
    (strong : ∀ i, critical ≤ a i) (nonneg : ∀ i j, 0 ≤ b i j)
    (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C)
    (tie : b 0 1 = c) :
    Tendsto (fun m => blockProbability m a b threshold) atTop (𝓝 (1 / 2)) := by
  simpa only [tie, lt_self_iff_false, ite_false, ite_true] using
    pair_phase c critical C c_pos above root a b strong nonneg threshold bounded

/-- The limit holds for every selection of a valid minimum-cut run, even if
the selection depends on the observed graph. -/
theorem pair_selected_phase
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (a : Fin 2 → ℝ) (b : Fin 2 → Fin 2 → ℝ)
    (strong : ∀ i, critical ≤ a i) (nonneg : ∀ i j, 0 ≤ b i j)
    (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C)
    (output : (m : ℕ) → Finset (Vertex 2 m × Vertex 2 m) → Finset (Finset (Vertex 2 m)))
    (valid : ∀ᶠ m in atTop, ∀ G ⊆ allEdges 2 m,
      RefinesByMinCut (weightGraph G) threshold univ (output m G)) :
    Tendsto (fun m => chance (allEdges 2 m) (blockChance a b)
      (fun G => output m G = plantedPartition 2 m)) atTop
      (𝓝 (if b 0 1 < c then 1 else if b 0 1 = c then 1 / 2 else 0)) := by
  refine pair_event_phase c critical C c_pos above root a b strong nonneg threshold bounded
    (fun m G => output m G = plantedPartition 2 m) ?_
  filter_upwards [eventually_gt_atTop 0, valid] with m hm ok G sub inside
  exact pair_output_iff hm G threshold inside (output m G) (ok G sub)

theorem pair_selected_critical
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (a : Fin 2 → ℝ) (b : Fin 2 → Fin 2 → ℝ)
    (strong : ∀ i, critical ≤ a i) (nonneg : ∀ i j, 0 ≤ b i j)
    (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C)
    (tie : b 0 1 = c)
    (output : (m : ℕ) → Finset (Vertex 2 m × Vertex 2 m) → Finset (Finset (Vertex 2 m)))
    (valid : ∀ᶠ m in atTop, ∀ G ⊆ allEdges 2 m,
      RefinesByMinCut (weightGraph G) threshold univ (output m G)) :
    Tendsto (fun m => chance (allEdges 2 m) (blockChance a b)
      (fun G => output m G = plantedPartition 2 m)) atTop (𝓝 (1 / 2)) := by
  simpa only [tie, lt_self_iff_false, ite_false, ite_true] using
    pair_selected_phase c critical C c_pos above root a b strong nonneg threshold bounded output valid

end ClusterCuts
