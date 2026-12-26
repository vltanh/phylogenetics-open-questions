module

public import ClusterCuts.SBM
public import ClusterCuts.CC

@[expose] public noncomputable section

namespace ClusterCuts

open Finset Filter Experiment
open scoped Topology Classical

theorem selected_sbm_phase {K : ℕ} (enough : 2 ≤ K)
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (a : Fin K → ℝ) (b : Fin K → Fin K → ℝ)
    (strong : ∀ i, critical ≤ a i) (symm : ∀ i j, b i j = b j i)
    (nonneg : ∀ i j, 0 ≤ b i j)
    (away : ∀ S A : Finset (Fin K), ProperSide S A → cutWeight b S A ≠ c)
    (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C)
    (out : (m : ℕ) → Finset (Vertex K m × Vertex K m) → Finset (Finset (Vertex K m)))
    (valid : ∀ m G, RefinesByMinCut (weightGraph G) threshold univ (out m G)) :
    Tendsto (fun m => chance (allEdges K m) (blockChance a b)
      (fun G => out m G = plantedPartition K m)) atTop
      (nhds (if quotientEligible b c then 1 else 0)) := by
  have ha := fun i => ((c_pos.trans above).trans_le (strong i)).le
  have h := (all_strong ha nonneg c critical C c_pos above root strong threshold bounded).and
    (all_agree ha nonneg symm c C threshold bounded away)
  have goal : (model a b ha nonneg).whp (fun m G => out m G = plantedPartition K m ↔
      quotientEligible b c) := by
    apply h.mono
    filter_upwards [eventually_gt_atTop 0] with m hm G _ hG
    exact quotient_recovery_iff enough hm _ _ _ _ (graph_nonneg G) nonneg hG.1 hG.2 _ (valid m G)
  simpa only [model] using whp.indicator (E := model a b ha nonneg)
    (P := fun m G => out m G = plantedPartition K m) _ goal

theorem weak_block_failure {K : ℕ}
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (a : Fin K → ℝ) (b : Fin K → Fin K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j)
    (i : Fin K) (pos : 0 < a i) (weak : a i < critical)
    (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => blockProbability m a b threshold) atTop (nhds 0) := by
  have weakLim := (block_region ha hb i).weak pos threshold c critical c_pos above root
    weak ⟨C,bounded⟩
  simp only [model] at weakLim
  simp_rw [block_probability_sum]
  apply squeeze_zero' _ _ weakLim
  · filter_upwards [(model a b ha hb).valid] with m hm using chance_nonneg _ _ hm _
  · filter_upwards [(model a b ha hb).valid] with m hm
    apply chance_mono _ _ hm
    intro G _ run
    have mem : block m i ∈ plantedPartition K m := by
      rw [planted_image]
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i))
    simpa only [card_block] using (run.member_robust mem).2

private lemma internal_connected {K : ℕ} {a : Fin K → ℝ} {b : Fin K → Fin K → ℝ}
    (ha : ∀ i, 1 < a i) (hb : ∀ i j, 0 ≤ b i j) :
    (model a b (fun i => (zero_lt_one.trans (ha i)).le) hb).whp (fun m G =>
      ∀ i : Fin K, Robust (weightGraph G) 0 (block m i)) := by
  apply whp.forall
  intro i
  obtain ⟨c,hc,hca,eq⟩ := cc_degree_choice _ (ha i)
  have R := block_region (fun i => (zero_lt_one.trans (ha i)).le) hb i
  have h := R.strong (zero_lt_one.trans (ha i)) (fun m => c * Real.log m) c _ hc hca eq
    le_rfl ⟨0,by simp⟩
  apply h.mono
  filter_upwards with m G _ rob A side
  exact (mul_nonneg hc.le (Real.log_natCast_nonneg m)).trans_lt (rob _ side)

private lemma inter_empty {K : ℕ} {a : Fin K → ℝ} {b : Fin K → Fin K → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j)
    (i j : Fin K) (lt : i < j) (no : b i j = 0) :
    (model a b ha hb).whp (fun _ G => interWeight (weightGraph G) i j = 0) := by
  apply whp.from_limit
  apply tendsto_const_nhds.congr'
  filter_upwards with m
  let D := block m i ×ˢ block m j
  have du : D ⊆ allEdges K m := by
    intro e he
    obtain ⟨x,y⟩ := mem_product.mp he
    exact mem_all.mpr (.inl (by rw [mem_block.mp x,mem_block.mp y]; exact lt))
  have eq (e) (he : e ∈ D) : blockChance a b e = 0 := by
    obtain ⟨x,y⟩ := mem_product.mp he
    simp [blockChance,mem_block.mp x,mem_block.mp y,lt.ne,no]
  have h := chance_no_hits _ _ D 0 du eq
  rw [sub_zero,one_pow] at h
  rw [← h]
  simp only [model,chance]
  congr 1
  ext G
  simp only [mem_filter,mem_powerset]
  apply and_congr_right
  intro sub
  rw [inter_count _ _ lt G sub]
  simp [D]

private lemma zero_cuts_iff {K : ℕ} (w : Fin K → Fin K → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (symm : ∀ i j, w i j = w j i) :
    (∀ S : Finset (Fin K), 2 ≤ S.card → ∃ A, ProperSide S A ∧ cutWeight w S A ≤ 0) ↔
      ∀ i j, i < j → w i j = 0 := by
  constructor
  · intro h i j hij
    obtain ⟨A, ⟨⟨x,hx⟩, sub, strict⟩, cheap⟩ :=
      h {i,j} (by simp [hij.ne])
    obtain ⟨y,hy,yn⟩ := not_subset.mp strict
    have eq : w x y = 0 := by
      apply le_antisymm _ (hw x y)
      refine le_trans ?_ cheap
      refine le_trans ?_ (single_le_sum (f := fun z => ∑ u ∈ ({i,j} : Finset (Fin K)) \ A, w z u)
        (fun z _ => sum_nonneg (fun u _ => hw z u)) hx)
      exact single_le_sum (f := w x) (fun u _ => hw x u) (mem_sdiff.mpr ⟨hy,yn⟩)
    have hx' := sub hx
    have ne : x ≠ y := fun e => yn (e ▸ hx)
    simp only [mem_insert,mem_singleton] at hx' hy
    rcases hx' with rfl|rfl <;> rcases hy with rfl|rfl <;> first | exact (ne rfl).elim | exact eq | exact (symm _ _).trans eq
  · intro zero S hs
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
    refine ⟨{i},⟨singleton_nonempty i,singleton_subset_iff.mpr hi,?_⟩,?_⟩
    · intro h
      have hl := card_le_card h
      rw [card_singleton] at hl
      omega
    · rw [cutWeight, sum_singleton]
      apply le_of_eq
      apply sum_eq_zero
      intro j hj
      have ne : i ≠ j := by simpa [ne_comm] using (mem_sdiff.mp hj).2
      rcases ne.lt_or_gt with lt|lt
      · exact zero i j lt
      · exact (symm _ _).trans (zero j i lt)

private lemma all_zero_event {K : ℕ} {a : Fin K → ℝ} {b : Fin K → Fin K → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j) :
    (model a b ha hb).whp (fun _ G => ∀ i j : Fin K, i < j →
      (interWeight (weightGraph G) i j = 0 ↔ b i j = 0)) := by
  apply whp.forall
  intro i
  apply whp.forall
  intro j
  by_cases lt : i < j
  · by_cases h : b i j = 0
    · simpa [h,lt] using inter_empty ha hb i j lt h
    have pos := lt_of_le_of_ne (hb i j) (Ne.symm h)
    apply (inter_near_lt ha hb i j lt (b i j) pos).mono
    filter_upwards with m G _ hG _
    apply iff_of_false _ h
    intro hz
    rw [hz,zero_div,zero_sub,abs_neg,abs_of_pos pos] at hG
    exact lt_irrefl _ hG
  · exact .of_eventually (by simp [lt])

theorem cc_block_phase {K : ℕ} (hK : 0 < K) (a : Fin K → ℝ) (b : Fin K → Fin K → ℝ)
    (ha : ∀ i, 1 < a i) (hb : ∀ i j, 0 ≤ b i j) :
    Tendsto (fun m => blockProbability m a b (fun _ => 0)) atTop
      (nhds (if ∀ i j, i < j → b i j = 0 then 1 else 0)) := by
  have pos := fun i => (zero_lt_one.trans (ha i)).le
  have goal : (model a b pos hb).whp (fun m G =>
      RefinesByMinCut (weightGraph G) (fun _ => 0) univ (plantedPartition K m) ↔
        ∀ i j, i < j → b i j = 0) := by
    apply ((internal_connected ha hb).and (all_zero_event pos hb)).mono
    filter_upwards [eventually_gt_atTop 0] with m hm G _ hG
    have nn (i j : Fin K) : 0 ≤ interWeight (weightGraph G) i j :=
      sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => graph_nonneg _ _ _))
    have iffout (P) (hr : RefinesByMinCut (weightGraph G) (fun _ => 0) univ P) :
        P = plantedPartition K m ↔ ∀ i j, i < j → b i j = 0 := by
      rw [constant_quotient_iff hK hm _ 0 (graph_nonneg G) hG.1 P hr,
        zero_cuts_iff _ nn (fun i j => inter_symm i j G)]
      exact forall_congr' fun i => forall_congr' fun j => forall_congr' (hG.2 i j)
    constructor
    · exact fun hr => (iffout _ hr).mp rfl
    · intro h
      obtain ⟨P,hr⟩ := minCut_exists (weightGraph G) (fun _ => 0) univ
      exact ((iffout P hr).mpr h) ▸ hr
  simp_rw [block_probability_sum]
  simpa only [model] using whp.indicator (E := model a b pos hb)
    (P := fun m G => RefinesByMinCut (weightGraph G) (fun _ => 0) univ
      (plantedPartition K m)) _ goal

end ClusterCuts
