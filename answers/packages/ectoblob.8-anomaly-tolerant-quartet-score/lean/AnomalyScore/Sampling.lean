module

public import AnomalyScore.Margin
public import AnomalyScore.Tail

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

open scoped Classical

variable {dist : BinaryGeneTree X → ℝ} {m : ℕ}

noncomputable def bit (s : QuartetTree X) (g : BinaryGeneTree X) :=
  if Displays g.val s then (1 : ℝ) else 0

theorem bit_mem (s : QuartetTree X) (g : BinaryGeneTree X) : bit s g ∈ Set.Icc (0 : ℝ) 1 := by
  unfold bit
  split <;> simp

theorem bit_mean (s : QuartetTree X) :
    ∑ g, dist g * bit s g = displayCF dist Subtype.val s := by
  apply sum_congr rfl
  intro g _
  simp [bit]

theorem plugin_eq (ω : Fin m → BinaryGeneTree X) (s : QuartetTree X) :
    plugin ω s = (∑ i, bit s (ω i)) / m := by
  simp [plugin, quartetCount, bit]

/-- `lem:stable` Binary gene trees give normalized empirical CFs. -/
theorem plugin_normalized (hm : 0 < m) (ω : Fin m → BinaryGeneTree X) (s : QuartetTree X) :
    ∑ t ∈ treesOn s.taxa, plugin ω t = 1 := by
  simp only [plugin_eq, ← sum_div]
  rw [sum_comm]
  have he (i : Fin m) : ∑ t ∈ treesOn s.taxa, bit t (ω i) = 1 := by
    obtain ⟨t,⟨ht,hd⟩,hu⟩ := (ω i).property.existsUnique_displays s.card_taxa
    rw [sum_eq_single_of_mem t ht]
    · exact ite_eq_left hd
    · intro u hm hne
      exact ite_eq_right (fun hu' => hne (hu u ⟨hm,hu'⟩))
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (by positivity)

/-- `lem:tails` A single one-sided tail controls crossing one third. -/
theorem crossing_tail (hd : IsDist dist) (hm : 0 < m) (s : QuartetTree X) :
    (iidProb dist m fun ω => crossed (displayCF dist Subtype.val s) (plugin ω s)) ≤
      Real.exp (-2 * (m : ℝ) * (1/3 - displayCF dist Subtype.val s)^2) := by
  let q := displayCF dist Subtype.val s
  by_cases h : q < 1/3
  · have hu := (one_sided_iid hd hm (bit s) (bit_mem s) q (bit_mean s)
      (sub_nonneg.mpr h.le)).1
    rw [add_sub_cancel] at hu
    refine (iidProb_mono hd ?_).trans hu
    intro ω hw
    rw [crossed, ite_eq_left h, plugin_eq] at hw
    exact hw
  · have hu := (one_sided_iid hd hm (bit s) (bit_mem s) q (bit_mean s)
      (sub_nonneg.mpr (le_of_not_gt h))).2
    rw [sub_sub_cancel, sub_sq_comm q] at hu
    refine (iidProb_mono hd ?_).trans hu
    intro ω hw
    rw [crossed, ite_eq_right h, plugin_eq] at hw
    exact hw

theorem union_tail (hd : IsDist dist) {ι : Type*} {m : ℕ} (A : Finset ι)
    (E : ι → (Fin m → BinaryGeneTree X) → Prop) :
    (iidProb dist m fun ω => ∃ i ∈ A, E i ω) ≤ ∑ i ∈ A, iidProb dist m (E i) := by
  have hu := iidProb_exists_le hd (fun i : A => E i)
  rw [← sum_attach]
  exact (iidProb_mono hd fun ω ⟨i,hi,he⟩ => ⟨⟨i,hi⟩,he⟩).trans hu

/-- `thm:risk` The failure event is covered by the relevant alternative-coordinate tails. -/
theorem risk_estimate (hd : IsDist dist) (hm : 0 < m) (r : X)
    {T : Finset (Finset X)} (ht : IsUnrootedTree T)
    (hw : ∀ s ∈ required r T, Winner (square (displayCF dist Subtype.val)) s) :
    (iidProb dist m fun ω => ¬ IsResolutionOf (start r (plugin ω)) T) ≤
      risk r T (displayCF dist Subtype.val) m := by
  have hi : (iidProb dist m fun ω => ¬ IsResolutionOf (start r (plugin ω)) T) ≤
      iidProb dist m (fun ω => SideError r T (displayCF dist Subtype.val) (plugin ω)) := by
    apply iidProb_mono hd
    intro ω hfail
    by_contra h
    exact hfail (stable_start ht hw (fun s => sum_displayCF_binaryGeneTree hd s.card_taxa)
      (plugin_normalized hm ω) h)
  refine hi.trans ((union_tail hd (required r T) (fun s ω => ∃ t ∈ s.alternatives,
    crossed (displayCF dist Subtype.val t) (plugin ω t))).trans (sum_le_sum ?_))
  intro s _
  exact (union_tail hd s.alternatives (fun t ω => crossed (displayCF dist Subtype.val t)
    (plugin ω t))).trans (sum_le_sum fun t _ => crossing_tail hd hm t)

end AnomalyScore
