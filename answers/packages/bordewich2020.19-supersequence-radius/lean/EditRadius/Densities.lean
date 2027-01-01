module

public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem diameter_bound {I : Type} [Fintype I] [Nonempty I] (T : I → Word) (d : ℕ)
    (diam : ∀ i j, lev (T i) (T j) ≤ d) (x : Word)
    (opt : ∀ y, ∑ i, lev x (T i) ≤ ∑ i, lev y (T i)) :
    ∀ i, lev x (T i) ≤ 2*d := by
  sorry

theorem group_support {I : Type} [Fintype I] (T : I → Word) (x y : Word)
    (opt : ∀ z, ∑ i, lev x (T i) ≤ ∑ i, lev z (T i))
    (A : Finset I) (g : ℕ) (pos : 0 < g) (cost : lev x y ≤ g)
    (far : ∀ i ∉ A, lev y (T i) + g ≤ lev x (T i)) :
    Fintype.card I ≤ 2*A.card := by
  sorry

theorem heavy_bound {I K : Type} [Fintype I] [DecidableEq K] (S : Finset I)
    (hn : S.Nonempty) (near : I → Finset K) (N : ℕ)
    (freq : ∀ i ∈ S, (near i).card ≤ N) (b : ℕ) (A : Finset K)
    (heavy : ∀ a ∈ A, S.card ≤ b * (S.filter fun i => a ∈ near i).card) :
    A.card ≤ b*N := by
  sorry

end EditRadius
