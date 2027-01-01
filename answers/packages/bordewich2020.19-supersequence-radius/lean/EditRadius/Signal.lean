module

public import EditRadius.Ties
public import EditRadius.Densities

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem median_pivot {A I K : Type} [Fintype A] [Nonempty A] [Fintype I]
    [DecidableEq K] (Z : A → Word) (d : A → A → ℕ)
    (g w : A → ℕ) (law : rounds d g w)
    (near : ∀ c e, lev (Z c) (Z e) ≤ d c e)
    (T : I → Word) (X : Word) (placement : ∀ c, lev X (Z c) ≤ g c)
    (opt : ∀ Y, ∑ i, lev (T i) X ≤ ∑ i, lev (T i) Y)
    (C Q r : ℕ) (hg : ∀ c, g c ≤ C) (hw : mass w ≤ Q)
    (keys : I → Finset K) (parts : Finset K) (size : parts.card ≤ r)
    (exactAway : ∀ i, Disjoint parts (keys i) → upperCost Z g (T i) ≤ lev (T i) X)
    (hn : (activeRows Z g w T).Nonempty) :
    ∃ a ∈ parts,
      (activeRows Z g w T).card ≤
        2*C*Q*r*((activeRows Z g w T).filter fun i => a ∈ keys i).card := by
  sorry

theorem no_signal {A I : Type} [Fintype A] [Nonempty A] [Fintype I]
    (Z : A → Word) (d : A → A → ℕ)
    (g w : A → ℕ) (law : rounds d g w)
    (near : ∀ c e, lev (Z c) (Z e) ≤ d c e)
    (T : I → Word) (he : activeRows Z g w T = ∅) (X Y : Word)
    (px : ∀ c, lev X (Z c) ≤ g c) (py : ∀ c, lev Y (Z c) ≤ g c) :
    ∀ i, lev (T i) X = lev (T i) Y := by
  sorry

end EditRadius
