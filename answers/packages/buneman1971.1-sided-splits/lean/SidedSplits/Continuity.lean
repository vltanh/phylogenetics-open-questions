module
public import SidedSplits.Core
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SidedSplits
open Finset
open scoped Classical

private lemma continuous_minimum {Y ι : Type} [TopologicalSpace Y] (s : Finset ι)
    (f : ι → Y → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous fun y => sInf ((fun i => f i y) '' (s : Set ι)) := by
  by_cases hs : s.Nonempty
  · simp_rw [← s.inf'_eq_csInf_image hs]
    exact Continuous.finset_inf'_apply hs (fun i _ => hf i)
  rw [Finset.not_nonempty_iff_eq_empty.mp hs]
  simp only [coe_empty, Set.image_empty]
  exact continuous_const

private lemma continuous_maximum {Y ι : Type} [TopologicalSpace Y] (s : Finset ι)
    (f : ι → Y → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous fun y => sSup ((fun i => f i y) '' (s : Set ι)) := by
  by_cases hs : s.Nonempty
  · simp_rw [← s.sup'_eq_csSup_image hs]
    exact Continuous.finset_sup'_apply hs (fun i _ => hf i)
  rw [Finset.not_nonempty_iff_eq_empty.mp hs]
  simp only [coe_empty, Set.image_empty]
  exact continuous_const

variable {X : Type} [DecidableEq X]

private lemma continuous_score (G A : Finset X) :
    Continuous (fun p : ℝ × Dissimilarity X => score G p.2 p.1 A) := by
  let f (q : X × X × X × X) (p : ℝ × Dissimilarity X) :=
    contrast p.2 p.1 q.1 q.2.1 q.2.2.1 q.2.2.2
  have h := continuous_minimum (A ×ˢ (A ×ˢ ((G \ A) ×ˢ (G \ A)))) f (by
    intro q
    unfold f contrast
    fun_prop)
  refine h.congr ?_
  intro p
  unfold score
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Prod.exists, mem_product, f]
  grind

private lemma continuous_globalGap (G A : Finset X) :
    Continuous (fun D : Dissimilarity X => globalGap G D A) := by
  let f (q : X × X) (D : Dissimilarity X) := D q.1 q.2
  have hf (q : X × X) : Continuous (f q) := by unfold f; fun_prop
  have h := (continuous_minimum (A ×ˢ (G \ A)) f hf).sub (continuous_maximum (A ×ˢ A) f hf)
  refine h.congr ?_
  intro D
  unfold globalGap
  apply congrArg₂ (fun x y : ℝ => x - y)
  · apply congrArg sInf
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Prod.exists, mem_product, f]
    grind
  · apply congrArg sSup
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Prod.exists, mem_product, f]
    grind

variable [Fintype X]

private lemma continuous_rebuild (w : ℝ × Dissimilarity X → Finset X → ℝ)
    (hw : ∀ A, Continuous (fun p => w p A)) :
    Continuous (fun p => reconstructionUsing (w p) p.1) := by
  have htot (x : X) : Continuous (fun p => totalAt (w p) x) := by
    apply continuous_finsetSum
    intro A _
    by_cases h : x ∈ A
    · simpa [h] using hw A
    simp only [h,ite_false]
    exact continuous_const
  refine continuous_pi fun x => continuous_pi fun y => ?_
  let _ : Nonempty X := ⟨x⟩
  have hmax : Continuous (fun p => height (w p)) := by
    have h := Continuous.finset_sup'_apply (f := fun x p => totalAt (w p) x)
      (univ_nonempty : (univ : Finset X).Nonempty) (fun x _ => htot x)
    simpa only [height,Finset.sup'_eq_csSup_image,coe_univ,Set.image_univ] using h
  have hboth : Continuous (fun p => sharedAt (w p) x y) := by
    apply continuous_finsetSum
    intro A _
    by_cases h : x ∈ A ∧ y ∈ A
    · simpa [h] using hw A
    simp only [h,ite_false]
    exact continuous_const
  by_cases eq : x = y
  · simp only [reconstructionUsing,eq,ite_true]
    exact continuous_const
  simp only [reconstructionUsing,eq,ite_false]
  exact ((((continuous_const.sub continuous_fst).div_const _).mul
    ((htot x).add (htot y))).add (continuous_fst.mul hmax)).sub hboth

/-- Theorem 2, continuity in the parameter and the input dissimilarity. -/
theorem reconstruction_continuous :
    Continuous (fun p : ℝ × Dissimilarity X => reconstruction p.2 p.1) := by
  apply continuous_rebuild (fun p => sideWeight univ p.2 p.1)
  intro A
  unfold sideWeight
  split_ifs
  · exact continuous_const.max (continuous_score univ A)
  exact continuous_const

theorem gapReconstruction_continuous :
    Continuous (fun p : ℝ × Dissimilarity X => gapReconstruction p.2 p.1) := by
  apply continuous_rebuild (fun p => gapWeight univ p.2 p.1)
  intro A
  unfold gapWeight
  split_ifs
  · have h0 : Continuous (fun p : ℝ × Dissimilarity X => score univ p.2 0 A) :=
      (continuous_score univ A).comp (continuous_const.prodMk continuous_snd)
    exact continuous_const.max (((continuous_const.sub continuous_fst).mul h0).add
      (continuous_fst.mul ((continuous_globalGap univ A).comp continuous_snd)))
  exact continuous_const

end SidedSplits
