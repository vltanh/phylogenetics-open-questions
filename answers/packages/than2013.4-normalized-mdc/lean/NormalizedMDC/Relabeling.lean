module

public import NormalizedMDC.Defs
public import Mathlib.Data.Finset.Image

@[expose] public section

noncomputable section

namespace NormalizedMDC
open Tree

/-- Relabel leaves without changing the rooted tree structure. -/
def relabel (f : ℕ → ℕ) : Tree → Tree
  | leaf a => leaf (f a)
  | node l r => node (relabel f l) (relabel f r)

theorem leaves_relabel (f : ℕ → ℕ) (t : Tree) :
    leaves (relabel f t) = (leaves t).image f := by
  induction t with
  | leaf a => simp [relabel, leaves]
  | node l r hl hr => simp [relabel, leaves, hl, hr, Finset.image_union]

theorem clades_relabel (f : ℕ → ℕ) (t : Tree) :
    clades (relabel f t) = (clades t).map (Finset.image f) := by
  induction t with
  | leaf a => rfl
  | node l r hl hr =>
    simp [relabel, clades, leaves, leaves_relabel, hl, hr, Finset.image_union]

theorem properClades_relabel (f : ℕ → ℕ) (t : Tree) :
    properClades (relabel f t) = (properClades t).map (Finset.image f) := by
  cases t with
  | leaf a => rfl
  | node l r => simp [relabel, properClades, clades_relabel]

/-- An injective change of taxon names preserves maximal contained gene subtrees. -/
theorem cover_relabel (f : ℕ → ℕ) (hf : Function.Injective f)
    (t : Tree) (U : Finset ℕ) :
    cover (relabel f t) (U.image f) = cover t U := by
  induction t with
  | leaf a =>
    unfold cover
    simp only [leaves_relabel, Finset.image_subset_image_iff hf]
    split <;> rfl
  | node l r hl hr =>
    unfold cover
    simp only [leaves_relabel, Finset.image_subset_image_iff hf]
    split
    · rfl
    · simp only [relabel, hl, hr]

/-- The actual recursive extra-lineage cost is independent of injective taxon names. -/
theorem dc_relabel (f : ℕ → ℕ) (hf : Function.Injective f) (g s : Tree) :
    dc (relabel f g) (relabel f s) = dc g s := by
  simp [dc, properClades_relabel, List.map_map, Function.comp_def, cover_relabel f hf]

theorem balanced_relabel (f : ℕ → ℕ) (t : Tree) :
    balanced (relabel f t) = balanced t := by
  cases t with
  | leaf a => rfl
  | node l r => cases l <;> cases r <;> rfl

theorem geneWeight_relabel (f : ℕ → ℕ) (a b : ℝ) (t : Tree) :
    geneWeight a b (relabel f t) = geneWeight a b t := by
  simp [geneWeight, balanced_relabel]

/-- The corrected loss on explicit trees, before choosing canonical indices. -/
def shapeCorrectedLoss (g s : Tree) : ℝ :=
  geneWeight 2 3 g * (if balanced s then 5 else 4) * (dc g s : ℝ)

theorem shapeCorrectedLoss_relabel (f : ℕ → ℕ) (hf : Function.Injective f)
    (g s : Tree) :
    shapeCorrectedLoss (relabel f g) (relabel f s) = shapeCorrectedLoss g s := by
  simp [shapeCorrectedLoss, geneWeight_relabel, balanced_relabel, dc_relabel f hf]

/-- Every finite-sample corrected score is unchanged after relabeling all taxa. -/
theorem sample_loss_relabel (f : ℕ → ℕ) (hf : Function.Injective f)
    (genes : List Tree) (s : Tree) :
    ((genes.map (relabel f)).map
      (fun g => shapeCorrectedLoss g (relabel f s))).sum =
      (genes.map (fun g => shapeCorrectedLoss g s)).sum := by
  simp [List.map_map, Function.comp_def, shapeCorrectedLoss_relabel f hf]

/-- Any pushed-forward gene law has exactly the same corrected candidate scores.
This applies to both finite MSC kernels and to empirical averages. -/
theorem expectation_loss_relabel (f : ℕ → ℕ) (hf : Function.Injective f)
    (E : (Tree → ℝ) → ℝ) (s : Tree) :
    E (fun g => shapeCorrectedLoss (relabel f g) (relabel f s)) =
      E (fun g => shapeCorrectedLoss g s) := by
  simp only [shapeCorrectedLoss_relabel f hf]

end NormalizedMDC
