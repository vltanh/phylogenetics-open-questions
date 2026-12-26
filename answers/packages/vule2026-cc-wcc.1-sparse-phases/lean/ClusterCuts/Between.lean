module

public import ClusterCuts.HighProb
public import ClusterCuts.QuotientBase
public import ClusterCuts.SumCuts

@[expose] public noncomputable section

namespace ClusterCuts

open Finset Filter Real
open scoped Classical Topology

lemma cross_small (b : ℝ) :
    Tendsto (fun m : ℕ => b * log m / (m : ℝ)^2) atTop (𝓝 0) := by
  simpa only [div_div, sq] using
    (small_probability b).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))

lemma within_valid (a : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ m : ℕ in atTop, a * log m / m ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [(small_probability a).eventually (gt_mem_nhds zero_lt_one)] with m hm
  exact ⟨div_nonneg (mul_nonneg ha (log_natCast_nonneg m)) (by positivity), le_of_lt hm⟩

lemma cross_valid (b : ℝ) (hb : 0 ≤ b) :
    ∀ᶠ m : ℕ in atTop, b * log m / (m : ℝ)^2 ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [(cross_small b).eventually (gt_mem_nhds zero_lt_one)] with m hm
  exact ⟨div_nonneg (mul_nonneg hb (log_natCast_nonneg m)) (by positivity), le_of_lt hm⟩

lemma threshold_multiple (t : ℕ → ℝ) (c C : ℝ)
    (bound : ∀ᶠ m in atTop, |t m - c * log (m:ℝ)| ≤ C) (j : ℕ) (hj : 0 < j) :
    ∃ D, ∀ᶠ m : ℕ in atTop, |t (j*m) - c * log (m:ℝ)| ≤ D := by
  have tend : Tendsto (fun m : ℕ => j*m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hj) tendsto_id
  refine ⟨C + |c*log j|, ?_⟩
  filter_upwards [tend.eventually bound, eventually_gt_atTop 0] with m h hm
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at h
  rw [show t (j*m) - c*log m = (t (j*m) - c*(log j + log m)) + c*log j by ring]
  exact (abs_add_le _ _).trans (add_le_add h le_rfl)

variable {K : ℕ}

def model (a : Fin K → ℝ) (b : Fin K → Fin K → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i j, 0 ≤ b i j) : Experiment (fun m => Vertex K m × Vertex K m) where
  pool := allEdges K
  prob := fun _ => blockChance a b
  valid := by
    have within := eventually_all.mpr (fun i => within_valid _ (ha i))
    have between := eventually_all.mpr (fun i => eventually_all.mpr (fun j => cross_valid _ (hb i j)))
    filter_upwards [within, between] with m h g e _
    unfold blockChance
    split
    · exact h _
    · exact g _ _

lemma mem_all {m : ℕ} {e : Vertex K m × Vertex K m} :
    e ∈ allEdges K m ↔ blockLex e.1 e.2 :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

lemma edge_direction {m : ℕ} (x y : Vertex K m) (ne : x ≠ y) :
    ((x,y) ∈ allEdges K m ↔ (y,x) ∉ allEdges K m) := by
  have hn : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
    by_contra! h
    exact ne (Prod.ext h.1 h.2)
  simp only [mem_all,blockLex]
  omega

lemma inter_count {m : ℕ} (i j : Fin K) (h : i < j)
    (G : Finset (Vertex K m × Vertex K m)) (sub : G ⊆ allEdges K m) :
    interWeight (weightGraph G) i j = ((G ∩ (block m i ×ˢ block m j)).card : ℝ) := by
  let D := block m i ×ˢ block m j
  rw [interWeight, ← sum_product' _ _ (weightGraph G)]
  have deq : G ∩ D = D.filter (fun e => e ∈ G) := by ext; simp [and_comm]
  rw [deq, ← sum_boole]
  refine sum_congr rfl ?_
  intro e he
  obtain ⟨x,y⟩ := mem_product.mp he
  have ne : (e.2,e.1) ∉ G := by
    intro rev
    have l := sub rev
    simp [mem_all, blockLex, mem_block.mp x, mem_block.mp y,
      not_lt.mpr h.le,h.ne'] at l
  simp [weightGraph,ne]

lemma inter_symm {m : ℕ} (i j : Fin K) (G : Finset (Vertex K m × Vertex K m)) :
    interWeight (weightGraph G) i j = interWeight (weightGraph G) j i := by
  unfold interWeight
  rw [sum_comm]
  simp [weightGraph, or_comm]

lemma cross_cdf (a : Fin K → ℝ) (b : Fin K → Fin K → ℝ)
    (i j : Fin K) (lt : i < j) (m : ℕ) (t : ℝ) :
    chance (allEdges K m) (blockChance a b)
      (fun G => interWeight (weightGraph G) i j ≤ t) =
    binTail (m^2) (b i j * log m / (m : ℝ)^2) t := by
  let D := block m i ×ˢ block m j
  have du : D ⊆ allEdges K m := by
    intro e he
    obtain ⟨x,y⟩ := mem_product.mp he
    exact mem_all.mpr (.inl (by rw [mem_block.mp x,mem_block.mp y]; exact lt))
  have eq (e) (he : e ∈ D) : blockChance a b e = b i j * log m / (m:ℝ)^2 := by
    obtain ⟨x,y⟩ := mem_product.mp he
    simp [blockChance,mem_block.mp x,mem_block.mp y,lt.ne]
  have size : D.card = m^2 := by rw [card_product,card_block,card_block,sq]
  rw [← size, ← chance_binTail _ _ _ _ _ du eq]
  unfold chance
  congr 1
  apply filter_congr
  intro G hg
  rw [inter_count i j lt G (mem_powerset.mp hg)]

lemma inter_limit {a : Fin K → ℝ} {b : Fin K → Fin K → ℝ}
    (_ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j)
    (i j : Fin K) (lt : i < j) (c : ℝ) (hc : 0 < c)
    (t : ℕ → ℝ) (ht : ∃ C, ∀ᶠ m in atTop, |t m - c * log (m:ℝ)| ≤ C) :
    Tendsto (fun m => chance (allEdges K m) (blockChance a b)
      (fun G => interWeight (weightGraph G) i j ≤ t m)) atTop
      (𝓝 (if b i j < c then 1 else if b i j = c then 1 / 2 else 0)) := by
  simp only [cross_cdf a b i j lt]
  refine bin_log_limit (fun m => m^2) _ t _ c hc (cross_valid _ (hb i j))
    (cross_small _) ⟨0, ?_⟩ ht
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [Nat.cast_pow, mul_div_cancel₀ _ (by positivity : (m:ℝ)^2 ≠ 0)]
  simp

lemma inter_near_lt {a : Fin K → ℝ} {b : Fin K → Fin K → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j)
    (i j : Fin K) (lt : i < j) :
    (model a b ha hb).near (fun m G => interWeight (weightGraph G) i j / log m)
      (b i j) := by
  intro ε he
  let E := model a b ha hb
  let δ := ε/2
  have hd : 0 < δ := half_pos he
  have hh : δ < ε := half_lt_self he
  have hi : E.whp (fun m G => interWeight (weightGraph G) i j ≤ (b i j + δ)*log m) := by
    apply Experiment.whp.from_limit
    have hp := hb i j
    simpa only [E, model, ite_eq_left (show b i j < b i j + δ by linarith)] using
      inter_limit ha hb i j lt (b i j + δ) (by linarith) (fun m => (b i j + δ)*log m)
        ⟨0, by simp⟩
  have lo : E.whp (fun m G => (b i j - ε)*log m < interWeight (weightGraph G) i j) := by
    by_cases l : b i j < ε
    · apply Experiment.whp.of_eventually
      filter_upwards [logNatTop.eventually (eventually_gt_atTop 0)] with m hm G _
      apply (mul_neg_of_neg_of_pos (sub_neg.mpr l) hm).trans_le
      exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by unfold weightGraph; split <;> norm_num))
    have h : E.whp (fun m G => ¬ interWeight (weightGraph G) i j ≤ (b i j - δ)*log m) := by
      unfold Experiment.whp
      simp only [not_not]
      simpa only [E, model, ite_eq_right (show ¬ b i j < b i j - δ by linarith),
        ite_eq_right (show ¬ b i j = b i j - δ by linarith)] using
        inter_limit ha hb i j lt (b i j - δ) (by linarith) (fun m => (b i j - δ)*log m)
          ⟨0, by simp⟩
    apply h.mono
    filter_upwards [logNatTop.eventually (eventually_gt_atTop 0)] with m hm G _ hG
    exact lt_trans (mul_lt_mul_of_pos_right (by linarith) hm) (lt_of_not_ge hG)
  apply (lo.and hi).mono
  filter_upwards [logNatTop.eventually (eventually_gt_atTop 0)] with m hm G _ hG
  have d := (lt_div_iff₀ hm).mpr hG.1
  have e := (div_le_iff₀ hm).mpr hG.2
  rw [abs_lt]
  constructor <;> linarith

end ClusterCuts
