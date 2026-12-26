module

public import TropicalConsensus.Defs

@[expose] public section

/-! Elementary Hilbert (symmetric tropical) metric and the Fermat--Weber loss. -/

namespace TropicalConsensus

open Finset

variable {ι : Type*} [Fintype ι] [Nonempty ι]

lemma le_peak (x : ι → ℝ) (i : ι) : x i ≤ peak x :=
  Finset.le_sup' x (mem_univ i)

lemma peak_le {x : ι → ℝ} {a : ℝ} (h : ∀ i, x i ≤ a) : peak x ≤ a :=
  Finset.sup'_le univ_nonempty x (fun i _ => h i)

lemma peak_mono {x y : ι → ℝ} (h : x ≤ y) : peak x ≤ peak y :=
  peak_le (fun i => (h i).trans (le_peak y i))

lemma peak_attained (x : ι → ℝ) : ∃ i, x i = peak x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' univ_nonempty x
  exact ⟨i, hi.symm⟩

@[simp] lemma peak_const (c : ℝ) : peak (fun _ : ι => c) = c := by
  exact Finset.sup'_eq_of_forall univ_nonempty _ (by simp)

lemma peak_shift (x : ι → ℝ) (c : ℝ) : peak (shift x c) = peak x + c := by
  apply le_antisymm
  · exact peak_le (fun i => add_le_add (le_peak x i) le_rfl)
  · obtain ⟨i, hi⟩ := peak_attained x
    simpa [shift, hi] using le_peak (shift x c) i

lemma peak_sup (x y : ι → ℝ) : peak (x ⊔ y) = max (peak x) (peak y) := by
  apply le_antisymm
  · exact peak_le (fun i => max_le_max (le_peak x i) (le_peak y i))
  · exact max_le (peak_mono le_sup_left) (peak_mono le_sup_right)

lemma peak_inf_le (x y : ι → ℝ) : peak (x ⊓ y) ≤ min (peak x) (peak y) :=
  le_min (peak_mono inf_le_left) (peak_mono inf_le_right)

lemma peak_submodular (x y : ι → ℝ) :
    peak (x ⊔ y) + peak (x ⊓ y) ≤ peak x + peak y := by
  rw [peak_sup]
  calc
    max (peak x) (peak y) + peak (x ⊓ y) ≤
        max (peak x) (peak y) + min (peak x) (peak y) :=
      add_le_add le_rfl (peak_inf_le x y)
    _ = peak x + peak y := max_add_min _ _

lemma tropicalDist_nonneg (x y : ι → ℝ) : 0 ≤ tropicalDist x y := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h₁ := le_peak (fun i => x i - y i) i
  have h₂ := le_peak (fun i => y i - x i) i
  unfold tropicalDist
  linarith

@[simp] lemma tropicalDist_self (x : ι → ℝ) : tropicalDist x x = 0 := by
  simp [tropicalDist]

lemma tropicalDist_comm (x y : ι → ℝ) : tropicalDist x y = tropicalDist y x := by
  unfold tropicalDist
  ring

lemma tropicalDist_shift_left (x y : ι → ℝ) (c : ℝ) :
    tropicalDist (shift x c) y = tropicalDist x y := by
  have h₁ : (fun i => shift x c i - y i) = shift (fun i => x i - y i) c := by
    funext i; simp [shift]; ring
  have h₂ : (fun i => y i - shift x c i) = shift (fun i => y i - x i) (-c) := by
    funext i; simp [shift]; ring
  simp only [tropicalDist, h₁, h₂, peak_shift]
  ring

lemma tropicalDist_shift_right (x y : ι → ℝ) (c : ℝ) :
    tropicalDist x (shift y c) = tropicalDist x y := by
  rw [tropicalDist_comm, tropicalDist_shift_left, tropicalDist_comm]

lemma tropicalDist_triangle (x y z : ι → ℝ) :
    tropicalDist x z ≤ tropicalDist x y + tropicalDist y z := by
  have h₁ : peak (fun i => x i - z i) ≤
      peak (fun i => x i - y i) + peak (fun i => y i - z i) := by
    apply peak_le
    intro i
    have a := le_peak (fun i => x i - y i) i
    have b := le_peak (fun i => y i - z i) i
    linarith
  have h₂ : peak (fun i => z i - x i) ≤
      peak (fun i => z i - y i) + peak (fun i => y i - x i) := by
    apply peak_le
    intro i
    have a := le_peak (fun i => z i - y i) i
    have b := le_peak (fun i => y i - x i) i
    linarith
  unfold tropicalDist
  linarith

lemma tropicalDist_submodular (x y v : ι → ℝ) :
    tropicalDist (x ⊔ y) v + tropicalDist (x ⊓ y) v ≤
      tropicalDist x v + tropicalDist y v := by
  have h₁ := peak_submodular (fun i => x i - v i) (fun i => y i - v i)
  have h₂ := peak_submodular (fun i => v i - x i) (fun i => v i - y i)
  have e₁ : (fun i => (x ⊔ y) i - v i) =
      (fun i => x i - v i) ⊔ (fun i => y i - v i) := by
    funext i; simp [max_sub_sub_right]
  have e₂ : (fun i => (x ⊓ y) i - v i) =
      (fun i => x i - v i) ⊓ (fun i => y i - v i) := by
    funext i; simp [min_sub_sub_right]
  have e₃ : (fun i => v i - (x ⊔ y) i) =
      (fun i => v i - x i) ⊓ (fun i => v i - y i) := by
    funext i; exact (min_sub_sub_left (v i) (x i) (y i)).symm
  have e₄ : (fun i => v i - (x ⊓ y) i) =
      (fun i => v i - x i) ⊔ (fun i => v i - y i) := by
    funext i; exact (max_sub_sub_left (v i) (x i) (y i)).symm
  simp only [tropicalDist, e₁, e₂, e₃, e₄]
  linarith

lemma continuous_peak : Continuous (peak : (ι → ℝ) → ℝ) := by
  exact Continuous.finset_sup'_apply univ_nonempty (fun i _ => continuous_apply i)

lemma continuous_tropicalDist (v : ι → ℝ) :
    Continuous (fun x => tropicalDist x v) := by
  unfold tropicalDist
  apply Continuous.add
  · exact continuous_peak.comp (continuous_pi (fun i => (continuous_apply i).sub continuous_const))
  · exact continuous_peak.comp (continuous_pi (fun i => continuous_const.sub (continuous_apply i)))

variable {σ : Type*} [Fintype σ]

lemma continuous_loss (v : σ → ι → ℝ) : Continuous (loss v) :=
  continuous_finsetSum _ (fun s _ => continuous_tropicalDist (v s))

lemma loss_nonneg (v : σ → ι → ℝ) (x : ι → ℝ) : 0 ≤ loss v x :=
  Finset.sum_nonneg (fun _ _ => tropicalDist_nonneg _ _)

lemma tropicalDist_le_loss (v : σ → ι → ℝ) (x : ι → ℝ) (s : σ) :
    tropicalDist x (v s) ≤ loss v x :=
  Finset.single_le_sum (fun _ _ => tropicalDist_nonneg _ _) (mem_univ s)

lemma loss_shift (v : σ → ι → ℝ) (x : ι → ℝ) (c : ℝ) :
    loss v (shift x c) = loss v x := by
  simp [loss, tropicalDist_shift_left]

lemma loss_submodular (v : σ → ι → ℝ) (x y : ι → ℝ) :
    loss v (x ⊔ y) + loss v (x ⊓ y) ≤ loss v x + loss v y := by
  simpa only [loss, ← Finset.sum_add_distrib] using
    Finset.sum_le_sum (fun s (_ : s ∈ (univ : Finset σ)) => tropicalDist_submodular x y (v s))

lemma IsFW.sup {v : σ → ι → ℝ} {x y : ι → ℝ} (hx : IsFW v x) (hy : IsFW v y) :
    IsFW v (x ⊔ y) := by
  intro z
  have h := loss_submodular v x y
  have h₁ := hy (x ⊓ y)
  have h₂ := hx z
  linarith

lemma IsFW.shift {v : σ → ι → ℝ} {x : ι → ℝ} (hx : IsFW v x) (c : ℝ) :
    IsFW v (shift x c) := by
  intro y; rw [loss_shift]; exact hx y

lemma isClosed_fw (v : σ → ι → ℝ) : IsClosed {x | IsFW v x} := by
  change IsClosed {x | ∀ y, loss v x ≤ loss v y}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (fun _ => isClosed_le (continuous_loss v) continuous_const)

end TropicalConsensus
