module
public import TreeProjection.Grid
public import TreeProjection.Recursive
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeProjection
open Finset
open scoped Classical

variable {V E I : Type}

variable {N A : Type}

private lemma keep_twice {T S : Finset N} (h : T ⊆ S) (x : N → ℕ) :
    keep T (keep S x) = keep T x := by
  funext i
  by_cases hi : i ∈ T
  · simp [keep, hi, h hi]
  · simp [keep, hi]

theorem grid_projection (M : Model N E A) (S T : Finset N) (F G : Finset E)
    (leaves : T ⊆ S) (edges : G ⊆ F) :
    Projection (grid M S F) (grid M T G) (keep T) := by
  apply restriction
  · funext i
    simp [keep, grid]
  · exact keep_twice leaves _
  · exact edges
  rintro x y _ ⟨_,_,_,l,legal,rfl⟩
  by_cases h : keep T x = keep T y
  · exact Or.inl h
  refine Or.inr ⟨M.charge l, ⟨h, keep_twice Subset.rfl _, keep_twice Subset.rfl _,
    l, ?_, rfl⟩, fun _ _ => rfl⟩
  intro i hi
  simpa only [advances, keep, ite_eq_left hi] using legal i (leaves hi)

variable [Fintype I]

theorem grid_safe (M : Model N E A) (S : Finset N) (F : Finset E)
    (T : I → Finset N) (G : I → Finset E)
    (leaves : ∀ i, T i ⊆ S) (edges : ∀ i, G i ⊆ F)
    (lo C z : I → ℝ) (L B : ℝ) (f : I → (N → ℕ) → ℝ)
    (bound : ∀ i v a, Through (grid M (T i) (G i)) allCells v a → lo i ≤ cost (G i) a)
    (tables : ∀ i, Correct (grid M (T i) (G i)) (C i) (f i))
    (nn : ∀ i, 0 ≤ z i) (pos : 0 < L)
    (cap : ∀ e ∈ F, load G z e ≤ L) (caps : Caps lo C z L B) :
    Safe (grid M S F) B (Pass (fun i => keep (T i)) f C z L B) := by
  exact safe_pass (fun i => grid M (T i) (G i)) _ lo C z L f
    (fun i => grid_projection M S _ F _ (leaves i) (edges i)) bound tables nn pos cap caps

end TreeProjection
