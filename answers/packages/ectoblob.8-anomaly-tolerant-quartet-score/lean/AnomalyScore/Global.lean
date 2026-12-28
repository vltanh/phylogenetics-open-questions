module

public import AnomalyScore.Robust
public import Ectoblob.External.Tinnik.Counts

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

open scoped Classical

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

variable {dist : BinaryGeneTree X → ℝ} {m : ℕ} {ε : ℝ}

theorem coordinate_tail (hd : IsDist dist) (hm : 0 < m) (he : 0 ≤ ε)
    (s : QuartetTree X) :
    (iidProb dist m fun ω => ε ≤ |plugin ω s - displayCF dist Subtype.val s|) ≤
      2 * Real.exp (-2 * (m : ℝ) * ε^2) := by
  let f := bit s
  let q := displayCF dist Subtype.val s
  obtain ⟨hu,hl⟩ := one_sided_iid hd hm (bit s) (bit_mem s) q (bit_mean s) he
  rw [two_mul]
  refine le_trans ?_ ((iidProb_or_le hd (n := m)
    (fun ω => q + ε ≤ (∑ i, f (ω i)) / m)
    (fun ω => (∑ i, f (ω i)) / m ≤ q - ε)).trans (add_le_add hu hl))
  refine iidProb_mono hd (fun ω h => ?_)
  rw [plugin_eq,le_abs] at h
  unfold f q
  rcases h with h | h
  · left
    linarith
  · right
    linarith

/-- `lem:uniform` The simultaneous error bound includes all quartet entries. -/
theorem all_coordinates (hd : IsDist dist) (hm : 0 < m) (he : 0 ≤ ε) :
    (iidProb dist m fun ω => ∃ s, ε ≤ |plugin ω s - displayCF dist Subtype.val s|) ≤
      6 * (Fintype.card X).choose 4 * Real.exp (-2 * (m : ℝ) * ε^2) := by
  refine (iidProb_exists_le hd (fun s ω => ε ≤ |plugin ω s - displayCF dist Subtype.val s|)).trans ?_
  refine le_trans (sum_le_sum fun s _ => coordinate_tail hd hm he s) ?_
  rw [sum_const, card_univ, External.Tinnik.card_quartetTree, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

/-- `thm:perturb` A single probability bound covers all admissible perturbations and near optima. -/
theorem global_bound {V E : Type*} {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (hd : IsDist dist) (hm : 0 < m) (he : 0 ≤ ε)
    (hl : ∀ s, Displays (treeOfBlobs N) s → LineNull (displayCF dist Subtype.val) s)
    (hx : CutExchangeable N (displayCF dist Subtype.val)) {γ : ℝ} (hγ : 0 < γ)
    (hg : SourceGap (treeOfBlobs N) (displayCF dist Subtype.val) γ)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hsize : 2 * (Fintype.card X).choose 4 * (12 * ε + δ) + η < 3 * γ^2) :
    (iidProb dist m fun ω => ∃ (w : QuartetTree X → ℝ) (T : Finset (Finset X)),
      (∀ s, |w s - square (plugin ω) s| ≤ δ) ∧ Near w η T ∧ ¬ IsResolutionOf T (treeOfBlobs N)) ≤
      6 * (Fintype.card X).choose 4 * Real.exp (-2 * (m : ℝ) * ε^2) := by
  refine (iidProb_mono hd ?_).trans (all_coordinates hd hm he)
  rintro ω ⟨w,T,hw,hfit,hbad⟩
  by_contra! h
  apply hbad
  refine near_resolves hN (fun s => sum_displayCF_binaryGeneTree hd s.card_taxa)
    hl hx hγ hg (by positivity) ?_ hη hsize hfit
  intro s
  obtain ⟨ha,hb⟩ := plugin_range hm ω s
  obtain ⟨hc,hd'⟩ := source_range hd s
  rw [abs_sub_comm]
  refine (abs_sub_le _ (square (plugin ω) s) _).trans ?_
  rw [add_comm]
  exact add_le_add ((centered_square_lipschitz ha hb hc hd').trans
    (mul_le_mul_of_nonneg_left (h s).le (by norm_num))) (hw s)

end AnomalyScore
