module
public import TreeProjection.Bellman
public import TreeProjection.Packing
public import TreeProjection.Routes
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeProjection
open Finset
open scoped Classical

variable {V E I : Type}

variable {P Q : Problem V E} {pi : V → V} {B : ℝ} {ok : V → Prop}

theorem intersection (tests : I → V → Prop) (sound : ∀ i, Safe P B (tests i)) :
    Safe P B (fun v => ∀ i, tests i v) := by
  exact fun v hv i => sound i v hv

theorem exact_region (f : V → ℝ) (h : Correct P B f) (v : V) :
    f v ≤ B ↔ Eligible P B v := by
  constructor
  · intro ok
    obtain ⟨a, g, eq⟩ := h.2 v ok
    exact ⟨a, g, eq.le.trans ok⟩
  · rintro ⟨a, g, b⟩
    exact (h.1 v a g b).trans b

variable [Fintype I]

theorem safe_pass (child : I → Problem V E) (π : I → V → V)
    (lo C z : I → ℝ) (L : ℝ) (f : I → V → ℝ)
    (pr : ∀ i, Projection P (child i) (π i))
    (bound : ∀ i v a, Through (child i) allCells v a → lo i ≤ cost (child i).edges a)
    (tables : ∀ i, Correct (child i) (C i) (f i))
    (nn : ∀ i, 0 ≤ z i) (pos : 0 < L)
    (cap : ∀ e ∈ P.edges, load (fun i => (child i).edges) z e ≤ L)
    (caps : Caps lo C z L B) : Safe P B (Pass π f C z L B) := by
  rintro v ⟨a, h, ha⟩
  let S := fun i => (child i).edges
  have sub : ∀ i, S i ⊆ P.edges := fun i => (pr i).subset
  choose b route cheap using fun i => project_through (pr i) h
  let x := fun i => cost (S i) a
  have lb : ∀ i, lo i ≤ x i := fun i => (bound i _ _ (route i)).trans (cheap i)
  have total : ∑ i, z i * x i ≤ L*B :=
    (packing P.edges S sub z a L (thru_nn h) cap).trans
      (mul_le_mul_of_nonneg_left ha pos.le)
  have small : ∀ i, x i ≤ B := fun i =>
    (sum_le_sum_of_subset_of_nonneg (sub i) fun e _ _ => thru_nn h e).trans ha
  have lim := cap_choice z lo x C L B nn lb total small caps
  have price : ∀ i, f i (π i v) ≤ x i := fun i =>
    ((tables i).1 _ _ (route i) ((cheap i).trans (lim i))).trans (cheap i)
  exact ⟨fun i => (price i).trans (lim i),
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (price i) (nn i)).trans total⟩

theorem recursive_step (child : I → Problem V E) (π : I → V → V)
    (lo C z : I → ℝ) (L : ℝ) (f : I → V → ℝ)
    (pr : ∀ i, Projection P (child i) (π i))
    (bound : ∀ i v a, Through (child i) allCells v a → lo i ≤ cost (child i).edges a)
    (tables : ∀ i, Correct (child i) (C i) (f i))
    (nn : ∀ i, 0 ≤ z i) (pos : 0 < L)
    (cap : ∀ e ∈ P.edges, load (fun i => (child i).edges) z e ≤ L)
    (caps : Caps lo C z L B)
    (d r g : V → ℝ) (fw : Forward P (Pass π f C z L B) d)
    (bw : Backward P (Pass π f C z L B) r)
    (out : Outputs P (Pass π f C z L B) B d r g) : Correct P B g := by
  exact exact_table d r g fw bw out
    (safe_pass child π lo C z L f pr bound tables nn pos cap caps)

end TreeProjection
