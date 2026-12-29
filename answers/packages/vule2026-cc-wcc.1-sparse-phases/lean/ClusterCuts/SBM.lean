module

public import ClusterCuts.Interior
public import ClusterCuts.Quotient

@[expose] public noncomputable section

namespace ClusterCuts

open Finset Filter Experiment
open scoped Topology Classical

variable {K : ℕ} {a : Fin K → ℝ} {b : Fin K → Fin K → ℝ}

lemma block_region (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j) (i : Fin K) :
    Region (model a b ha hb) (a i) (fun m => block m i) where
  size m := card_block m i
  orient _ x _ y _ := edge_direction x y
  constant m e _ x y := by
    simp [model,blockChance,mem_block.mp x,mem_block.mp y]

lemma inter_near (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j) (symm : ∀ i j, b i j = b j i)
    (i j : Fin K) (ne : i ≠ j) :
    (model a b ha hb).near (fun m G => interWeight (weightGraph G) i j / Real.log m) (b i j) := by
  rcases ne.lt_or_gt with h|h
  · exact inter_near_lt ha hb i j h
  · simp_rw [inter_symm i j, symm i j]
    exact inter_near_lt ha hb j i h

lemma cut_near (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j) (symm : ∀ i j, b i j = b j i)
    (S A : Finset (Fin K)) :
    (model a b ha hb).near
      (fun m G => cutWeight (interWeight (weightGraph G)) S A / Real.log m) (cutWeight b S A) := by
  simp only [cutWeight, sum_div]
  apply near.sum A (fun i m G => ∑ j ∈ S \ A, interWeight (weightGraph G) i j / Real.log m)
    (fun i => ∑ j ∈ S \ A, b i j)
  intro i hi
  apply near.sum (S \ A) (fun j m G => interWeight (weightGraph G) i j / Real.log m) (b i)
  intro j hj
  exact inter_near ha hb symm i j (fun h => (mem_sdiff.mp hj).2 (h ▸ hi))

lemma all_agree (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j) (symm : ∀ i j, b i j = b j i)
    (c C : ℝ) (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C)
    (away : ∀ S A : Finset (Fin K), ProperSide S A → cutWeight b S A ≠ c) :
    (model a b ha hb).whp (fun m G => ∀ S A : Finset (Fin K), ProperSide S A →
      (cutWeight (interWeight (weightGraph G)) S A ≤ threshold (S.card*m) ↔
        cutWeight b S A < c)) := by
  apply whp.forall
  intro S
  apply whp.forall
  intro A
  by_cases h : ProperSide S A
  · have card := card_pos.mpr (h.1.mono h.2.1)
    have bound := threshold_multiple threshold c C bounded _ card
    have r := log_ratio _ _ bound
    apply ((cut_near ha hb symm S A).compare _ r (away S A h)).mono
    filter_upwards [logNatTop.eventually (eventually_gt_atTop 0)] with m hm G _ hG _
    rwa [div_le_div_iff_of_pos_right hm] at hG
  · exact .of_eventually (by simp [h])

lemma all_strong (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j)
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (strong : ∀ i, critical ≤ a i)
    (threshold : ℕ → ℝ) (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C) :
    (model a b ha hb).whp (fun m G => ∀ i : Fin K, ∀ n : ℕ, 1 ≤ n → n ≤ K →
      Robust (weightGraph G) (threshold (n*m)) (block m i)) := by
  apply whp.forall
  intro i
  have h := whp.all (E := model a b ha hb) (Icc 1 K)
    (fun n m G => Robust (weightGraph G) (threshold (n*m)) (block m i)) (by
      intro n hn
      exact (block_region ha hb i).strong ((c_pos.trans above).trans_le (strong i))
        _ c critical c_pos above root (strong i)
        (threshold_multiple threshold c C bounded n (mem_Icc.mp hn).1))
  simpa only [mem_Icc,and_imp] using h

lemma graph_nonneg {V : Type} [DecidableEq V] (G : Finset (V × V)) (x y : V) :
    0 ≤ weightGraph G x y := by unfold weightGraph; split <;> norm_num

lemma block_probability_sum (m : ℕ) (a : Fin K → ℝ) (b : Fin K → Fin K → ℝ) (k : ℕ → ℝ) :
    blockProbability m a b k = chance (allEdges K m) (blockChance a b)
      (fun G => RefinesByMinCut (weightGraph G) k univ (plantedPartition K m)) := rfl

set_option maxHeartbeats 800000 in
theorem sbm_quotient_phase {K : ℕ} (enough : 2 ≤ K)
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (a : Fin K → ℝ) (b : Fin K → Fin K → ℝ)
    (strong : ∀ i, critical ≤ a i) (symm : ∀ i j, b i j = b j i)
    (nonneg : ∀ i j, 0 ≤ b i j)
    (away : ∀ S A : Finset (Fin K), ProperSide S A → cutWeight b S A ≠ c)
    (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => blockProbability m a b threshold) atTop
      (nhds (if quotientEligible b c then 1 else 0)) := by
  have ha := fun i => ((c_pos.trans above).trans_le (strong i)).le
  have h := (all_strong ha nonneg c critical C c_pos above root strong threshold bounded).and
    (all_agree ha nonneg symm c C threshold bounded away)
  have goal : (model a b ha nonneg).whp (fun (m : ℕ) G =>
      RefinesByMinCut (weightGraph G) threshold univ (plantedPartition K m) ↔
      quotientEligible b c) := by
    apply h.mono
    filter_upwards [eventually_gt_atTop 0] with m hm G _ hG
    exact quotient_run_iff enough hm _ _ _ _ (graph_nonneg G) nonneg hG.1 hG.2
  simp_rw [block_probability_sum]
  simpa only [model] using whp.indicator (E := model a b ha nonneg) (P := fun m G =>
    RefinesByMinCut (weightGraph G) threshold univ (plantedPartition K m)) _ goal

end ClusterCuts
