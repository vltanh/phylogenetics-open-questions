module

public import TwoCycleChains.Regular
public import TwoCycleChains.Response

@[expose] public noncomputable section
namespace TwoCycleChains
open scoped BigOperators

open Filter
open scoped Topology

lemma active_open : IsOpen {p | active p} := by
  simp only [active,Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  exact isOpen_Ioo.preimage (continuous_apply i)

lemma block_active {p : Summary} (hp : active p) : admissible (block p) := by
  intro s hs
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · exact ⟨hp 0,hp 1,hp 2⟩
  exact hp 3

lemma block_summary (p : Summary) : summary (block p) = blockMap p := by
  funext i
  fin_cases i <;> simp [summary,block,blockMap,signature,combine]

private def correct (v r : Summary) : Summary :=
  ![v 0/r 0,v 1/r 1,v 2/r 2,(v 3-r 3)/r 2]

private lemma correct_cont (v : Summary) : ContinuousAt (correct v) (summary []) := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp [correct]
  all_goals apply ContinuousAt.div
  all_goals first | exact continuousAt_const | exact (continuous_apply _).continuousAt |
    exact continuousAt_const.sub (continuous_apply _).continuousAt | simp [summary]

private lemma correct_id (v : Summary) : correct v (summary []) = v := by
  funext i
  fin_cases i <;> simp [correct,summary]

theorem local_absorption (p : Summary) (hp : active p) (hr : p ∈ regularSet)
    (U : Set Summary) (hu : U ∈ 𝓝 p) :
    ∀ᶠ r in 𝓝 (summary []), ∃ q, q ∈ U ∧ active q ∧ q ∈ regularSet ∧
      combine r (blockMap q) = blockMap p := by
  have hs : ∀ᶠ r in 𝓝 (summary []), correct (blockMap p) r ∈
      blockMap '' (U ∩ {v | active v} ∩ regularSet) := by
    apply (correct_cont (blockMap p)).eventually
    rw [correct_id]
    exact regular_image p hr _ (inter_mem (inter_mem hu (active_open.mem_nhds hp))
      (regular_open.mem_nhds hr))
  have hn (i : Fin 4) (hi : summary [] i ≠ 0) :
      ∀ᶠ r in 𝓝 (summary []), r i ≠ 0 :=
    (isOpen_ne_fun (continuous_apply i) continuous_const).mem_nhds hi
  filter_upwards [hs,hn 0 (by simp [summary]),hn 1 (by simp [summary]),hn 2 (by simp [summary])]
    with r hv h₀ h₁ h₂
  obtain ⟨q,⟨⟨hq,ha⟩,hr'⟩,he⟩ := hv
  refine ⟨q,hq,ha,hr',?_⟩
  rw [he]
  funext i
  fin_cases i <;> simp [correct,combine]
  all_goals field_simp
  ring

end TwoCycleChains
