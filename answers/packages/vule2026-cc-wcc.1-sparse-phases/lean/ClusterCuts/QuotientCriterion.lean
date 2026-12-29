module

public import ClusterCuts.QuotientBase

public noncomputable section

namespace ClusterCuts

open Finset
open scoped Classical

/-- If a qualifying cut remains qualifying on every subset it splits,
a run ending in singletons separates every nontrivial induced subset. -/
theorem induced_cuts_of_singletons {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (threshold : ℕ → ℝ)
    (hereditary : ∀ S A T, ProperSide S A → cutWeight w S A ≤ threshold S.card →
      T ⊆ S → ProperSide T (T ∩ A) → cutWeight w T (T ∩ A) ≤ threshold T.card)
    (S : Finset V) (P : Finset (Finset V)) (run : RefinesByMinCut w threshold S P)
    (single : ∀ U ∈ P, U.card = 1) :
    ∀ T ⊆ S, 2 ≤ T.card → ∃ A, ProperSide T A ∧ cutWeight w T A ≤ threshold T.card := by
  induction run with
  | stop S h =>
    intro T ht hT
    have hS := single S (mem_singleton_self S)
    have := card_le_card ht
    omega
  | split S A L R side cheap _ _ _ left right =>
    intro T ht hT
    by_cases ha : T ⊆ A
    · exact left (fun U hu => single U (mem_union_left _ hu)) T ha hT
    by_cases hc : T ⊆ S \ A
    · exact right (fun U hu => single U (mem_union_right _ hu)) T hc hT
    have hp : ProperSide T (T ∩ A) := by
      refine ⟨?_, inter_subset_left, fun h => ha (h.trans inter_subset_right)⟩
      by_contra hn
      exact hc (fun _ hx => mem_sdiff.mpr ⟨ht hx, fun hy => hn ⟨_, mem_inter.mpr ⟨hx, hy⟩⟩⟩)
    exact ⟨T ∩ A, hp, hereditary S A T side cheap ht hp⟩

/-- If every nontrivial induced subset has a qualifying cut, no such
subset can be terminal. -/
theorem singletons_of_induced_cuts {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (threshold : ℕ → ℝ) (S : Finset V) (P : Finset (Finset V)) (hne : S.Nonempty)
    (run : RefinesByMinCut w threshold S P)
    (cuts : ∀ T ⊆ S, 2 ≤ T.card → ∃ A, ProperSide T A ∧ cutWeight w T A ≤ threshold T.card) :
    P = S.image (fun i => ({i} : Finset V)) := by
  induction run with
  | stop S h =>
    have hS : S.card = 1 := by
      have hp := card_pos.mpr hne
      by_contra hn
      obtain ⟨A, ha, cheap⟩ := cuts S (Subset.refl _) (by omega)
      exact (h _ ha).not_ge cheap
    obtain ⟨x,rfl⟩ := card_eq_one.mp hS
    rw [image_singleton]
  | split S A L R side _ _ _ _ left right =>
    rw [left side.1 (fun T ht => cuts T (ht.trans side.2.1)),
      right (sdiff_nonempty.mpr side.2.2) (fun T ht => cuts T (ht.trans sdiff_subset)),
      ← image_union, union_sdiff_of_subset side.2.1]

theorem singleton_output_iff {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (threshold : ℕ → ℝ)
    (hereditary : ∀ S A T, ProperSide S A → cutWeight w S A ≤ threshold S.card →
      T ⊆ S → ProperSide T (T ∩ A) → cutWeight w T (T ∩ A) ≤ threshold T.card)
    (S : Finset V) (P : Finset (Finset V)) (hne : S.Nonempty)
    (run : RefinesByMinCut w threshold S P) :
    P = S.image (fun i => ({i} : Finset V)) ↔
      ∀ T ⊆ S, 2 ≤ T.card → ∃ A, ProperSide T A ∧ cutWeight w T A ≤ threshold T.card := by
  constructor
  · intro hP
    apply induced_cuts_of_singletons w threshold hereditary S P run
    rw [hP]
    intro U hu
    obtain ⟨x, _, rfl⟩ := mem_image.mp hu
    exact card_singleton _
  · exact singletons_of_induced_cuts w threshold S P hne run

/-- For a fixed threshold nonnegative weights make eligibility hereditary,
including for cuts with asymmetric weights. -/
theorem constant_singleton_output_iff {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (hw : ∀ u v, 0 ≤ w u v) (k : ℝ)
    (S : Finset V) (P : Finset (Finset V)) (hne : S.Nonempty)
    (run : RefinesByMinCut w (fun _ => k) S P) :
    P = S.image (fun i => ({i} : Finset V)) ↔
      ∀ T ⊆ S, 2 ≤ T.card → ∃ A, ProperSide T A ∧ cutWeight w T A ≤ k := by
  exact singleton_output_iff w (fun _ => k)
    (fun _ A _ _ cheap ht _ => (cutWeight_restrict w hw ht A).trans cheap) S P hne run

end ClusterCuts
