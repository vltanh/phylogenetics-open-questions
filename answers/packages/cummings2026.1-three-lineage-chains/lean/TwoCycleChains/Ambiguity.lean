module

public import TwoCycleChains.Absorb

@[expose] public noncomputable section
namespace TwoCycleChains
open scoped BigOperators

open Filter
open scoped Topology

lemma pad_step (n : ℕ) (ε : ℝ) : paddedBlocks (n+1) ε =
    block ![1/2,1-ε,1-ε,1-ε] ++ paddedBlocks n ε := by
  simp only [paddedBlocks,List.replicate_succ,List.flatten_cons]

lemma pad_active (n : ℕ) (ε : ℝ) (he : interior ε) : admissible (paddedBlocks n ε) := by
  induction n with
  | zero => simp [paddedBlocks,admissible]
  | succ n ih =>
    have ha : active ![1/2,1-ε,1-ε,1-ε] := by
      obtain ⟨he0,he1⟩ := he
      intro i
      fin_cases i <;> norm_num [interior] <;> constructor <;> linarith
    intro s hs
    rw [pad_step,List.mem_append] at hs
    exact hs.elim (block_active ha s) (ih s)

lemma pad_count (n : ℕ) (ε : ℝ) : cycleCount (paddedBlocks n ε) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pad_step]
    unfold cycleCount at *
    simp [block,ih]

lemma pad_identity (n : ℕ) : summary (paddedBlocks n 0) = summary [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pad_step,summary_append,ih,block_summary]
    funext i
    fin_cases i <;> norm_num [combine,summary,blockMap,survive2,survive3,survive4,offset4]

lemma pad_continuous (n : ℕ) : Continuous fun ε => summary (paddedBlocks n ε) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [pad_step,summary_append,block_summary]
    have h : Continuous fun ε : ℝ => blockMap ![1/2,1-ε,1-ε,1-ε] := by
      apply block_analytic.continuous.comp
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    apply continuous_pi
    intro i
    have ha := continuous_pi_iff.mp h
    have hb := continuous_pi_iff.mp ih
    fin_cases i
    · exact (ha 0).mul (hb 0)
    · exact (ha 1).mul (hb 1)
    · exact (ha 2).mul (hb 2)
    exact (ha 3).add ((ha 2).mul (hb 3))

theorem regular_padding (p : Summary) (hp : active p) (hr : p ∈ regularSet)
    (U : Set Summary) (hu : U ∈ 𝓝 p) (n : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), interior ε ∧ ∃ q, q ∈ U ∧ active q ∧ q ∈ regularSet ∧
      Equivalent (paddedBlocks n ε ++ block q) (block p) := by
  have ht : Tendsto (fun ε => summary (paddedBlocks n ε)) (𝓝[>] (0 : ℝ)) (𝓝 (summary [])) := by
    rw [← pad_identity n]
    exact (pad_continuous n).continuousWithinAt
  filter_upwards [ht.eventually (local_absorption p hp hr U hu), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hs h0 h1
  obtain ⟨q,hq,ha,hr',he⟩ := hs
  refine ⟨⟨h0,h1⟩,q,hq,ha,hr',?_⟩
  rw [summary_iff,summary_append,block_summary,block_summary]
  exact he

theorem generic_extra_cycles (p : Summary) (hp : active p) (hr : p ∈ regularSet)
    (before after : List Segment) (n : ℕ) :
    ∃ ps, admissible ps ∧ cycleCount ps = n+1 ∧
      Equivalent (before ++ ps ++ after) (before ++ block p ++ after) := by
  obtain ⟨ε,he,q,_,hq,_,heq⟩ := (regular_padding p hp hr _ univ_mem n).exists
  refine ⟨paddedBlocks n ε ++ block q,?_,?_,?_⟩
  · intro s hs
    exact (List.mem_append.mp hs).elim (pad_active n ε he s) (block_active hq s)
  · have hc := pad_count n ε
    unfold cycleCount at *
    rw [List.countP_append,hc]
    rfl
  rw [summary_iff] at heq ⊢
  rw [summary_append,summary_append before,heq,summary_append (before ++ _),
    summary_append before]

end TwoCycleChains
