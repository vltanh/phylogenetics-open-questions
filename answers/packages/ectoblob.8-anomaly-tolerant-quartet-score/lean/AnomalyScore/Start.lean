module

public import AnomalyScore.Sampling

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

open scoped Classical

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

variable {dist : BinaryGeneTree X → ℝ} {r : X} {T : Finset (Finset X)}

theorem risk_limit (hd : IsDist dist)
    (hw : ∀ s ∈ required r T, Winner (square (displayCF dist Subtype.val)) s) :
    Tendsto (risk r T (displayCF dist Subtype.val)) atTop (𝓝 0) := by
  let p := displayCF dist Subtype.val
  have ht (s : QuartetTree X) (hs : s ∈ required r T) (t : QuartetTree X)
      (hm : t ∈ s.alternatives) :
      Tendsto (fun m : ℕ => Real.exp (-2 * (m : ℝ) * (1/3 - p t)^2)) atTop (𝓝 0) := by
    obtain ⟨a,b,hne,ha⟩ := QuartetTree.exists_alternatives s
    have hg := (winning_iff hne ha (sum_displayCF_binaryGeneTree hd s.card_taxa)).mp (hw s hs)
    have h0 : p t ≠ 1 / 3 := by
      rw [ha,mem_insert,mem_singleton] at hm
      rcases hm with rfl | rfl <;> rcases hg with ⟨h,hh⟩ | ⟨h,hh⟩ <;> unfold p <;> linarith
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr h0.symm)
    have h₁ : Tendsto (fun m : ℕ => 2 * (m : ℝ) * (1/3 - p t)^2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_const hp
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h₁)
  have hu (s : QuartetTree X) (hs : s ∈ required r T) :=
    tendsto_finsetSum (a := fun _ => (0 : ℝ)) s.alternatives (ht s hs)
  simpa only [sum_const_zero] using! tendsto_finsetSum (a := fun s => ∑ _ ∈ s.alternatives, (0 : ℝ))
    (required r T) hu

/-- `cor:start` A fixed pivot taxon gives a consistent starting resolution. -/
theorem start_consistency (hd : IsDist dist) (ht : IsUnrootedTree T)
    (hw : ∀ s ∈ required r T, Winner (square (displayCF dist Subtype.val)) s) :
    Tendsto (fun m => iidProb dist m fun ω => IsResolutionOf (start r (plugin ω)) T)
      atTop (𝓝 1) := by
  have hl : Tendsto (fun m => 1 - risk r T (displayCF dist Subtype.val) m) atTop (𝓝 1) :=
    by simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub (risk_limit hd hw)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun m => iidProb_le_one hd _ _)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have he := risk_estimate hd hm r ht hw
  rw [iidProb_not hd] at he
  linarith

/-- `thm:risk` The gap bound depends only on rooted displayed quartets. -/
theorem empirical_bound (hd : IsDist dist) (ht : IsUnrootedTree T)
    (hw : ∀ s ∈ required r T, Winner (square (displayCF dist Subtype.val)) s)
    (hl : ∀ s ∈ required r T, LineNull (displayCF dist Subtype.val) s)
    {γ : ℝ} (hγ : 0 < γ) (hgap : Gap r T (displayCF dist Subtype.val) γ)
    {m : ℕ} (hm : 0 < m) :
    (iidProb dist m fun ω => ¬ IsResolutionOf (start r (plugin ω)) T) ≤
      2 * ((Fintype.card X - 1).choose 3 : ℝ) * Real.exp (-2 * (m : ℝ) * γ^2 / 9) :=
  (risk_estimate hd hm r ht hw).trans (risk_bound ht hl
    (fun s => sum_displayCF_binaryGeneTree hd s.card_taxa) hγ hgap m)

end AnomalyScore
