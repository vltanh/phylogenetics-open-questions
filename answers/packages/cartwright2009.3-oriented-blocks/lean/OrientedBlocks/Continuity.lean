module

public import OrientedBlocks.FitDefs
public import OrientedBlocks.Length

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ Θ : Type} [TopologicalSpace Θ] {b : Θ → Parameters} {e : Θ → Emissions σ}

theorem continuous_convolve {f g : Θ → WordPair σ → ℝ}
    (hf : ∀ p, Continuous fun t => f t p) (hg : ∀ p, Continuous fun t => g t p)
    (p : WordPair σ) : Continuous fun t => convolve (f t) (g t) p :=
  continuous_finsetSum _ (fun _ _ => continuous_finsetSum _
    (fun _ _ => (hf _).mul (hg _)))

theorem continuous_cycle (h : continuousData b e) (p : WordPair σ) :
    Continuous fun t => cycleWeight (b t) (e t) p := by
  obtain ⟨hp,hu,hd,hi,hl,hs⟩ := h
  have hw (x : List σ) : Continuous fun t => wordWeight (e t) x := by
    induction x with
    | nil => exact continuous_const
    | cons x xs ih => exact (hl x).mul ih
  have hz (x y : List σ) : Continuous fun t => sharedWord (e t) (x,y) := by
    induction x generalizing y with
    | nil => exact continuous_const
    | cons x xs ih =>
      cases y with
      | nil => exact continuous_const
      | cons y ys => exact (hs x y).mul (ih ys)
  have ha (p : WordPair σ) : Continuous fun t => ancestorWeight (b t) (e t) p := by
    unfold ancestorWeight
    split
    · split
      · exact (continuous_const.sub (hp 0)).mul (continuous_const.sub (hp 1))
      · exact (((continuous_const.sub (hp 0)).mul (hp 1)).mul (hd _)).mul (hw _)
    · split
      · exact (((hp 0).mul (continuous_const.sub (hp 1))).mul (hd _)).mul (hw _)
      · split
        · exact (((hp 0).mul (hp 1)).mul (hd _)).mul (hz _ _)
        · exact continuous_const
  have hn (i : Fin 2) (x : List σ) :
      Continuous fun t => insertWeight (b t) (e t) i x := by
    unfold insertWeight
    split
    · exact continuous_const.sub (hu i)
    · exact ((hu i).mul (hi _)).mul (hw _)
  have h₁ (p : WordPair σ) :
      Continuous fun t => firstInsertWeight (b t) (e t) p := by
    unfold firstInsertWeight
    split
    · exact hn _ _
    · exact continuous_const
  have h₂ (p : WordPair σ) :
      Continuous fun t => secondInsertWeight (b t) (e t) p := by
    unfold secondInsertWeight
    split
    · exact hn _ _
    · exact continuous_const
  exact continuous_convolve (continuous_convolve ha h₁) h₂ p

theorem continuous_likelihood [Fintype σ] {count : Mass} (hc : probabilityMass count)
    (hb : ∀ t, valid (b t)) (he : ∀ t, validEmissions (e t))
    (h : continuousData b e) : Continuous (sequenceLaw count b e) := by
  have hr (n : ℕ) (p : WordPair σ) :
      Continuous fun t => repeatedCycles (cycleWeight (b t) (e t)) n p := by
    induction n generalizing p with
    | zero => exact continuous_const
    | succ n ih => exact continuous_convolve ih (continuous_cycle h) p
  refine continuous_pi fun p => continuous_tsum (fun n =>
    (continuous_const (y := count n)).mul (hr n p)) hc.2.1 ?_
  intro n t
  obtain ⟨h₁,h₂⟩ := repeat_range (hb t) (he t) n p
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hc.1 n) h₁)]
  exact mul_le_of_le_one_right (hc.1 n) h₂
end OrientedBlocks
