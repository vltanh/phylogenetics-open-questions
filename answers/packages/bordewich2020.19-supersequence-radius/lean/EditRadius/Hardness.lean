module

public import EditRadius.Corpus
public import EditRadius.HardRadius

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Theorem C** (`ext:hard`). The unrestricted sum threshold on words is equivalent to the selection problem. -/
theorem clique_median (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    picked k V G ↔ ∃ X, ∑ i, lev (inputWords k V G i) X ≤ costBound k V G := by
  have fits : enoughRows k V G ≤ (instanceRows k V G).card*(k+1) :=
    (budget_fits k V G hv).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  rw [median_reduction k V G hv]
  constructor
  · rintro ⟨l,x,h⟩
    refine ⟨spell number l x,?_⟩
    rw [word_cost, costBound, Nat.le_sub_iff_add_le fits]
    exact h
  rintro ⟨X,h⟩
  obtain ⟨x,hx⟩ := decode X
  refine ⟨X.length,x,?_⟩
  rw [choiceBudget,← word_cost,hx]
  exact (Nat.le_sub_iff_add_le fits).mp h

/-- **Theorem C** (`ext:hard`). Requiring the same sum bound and a radius no greater than the input length gives the same selection problem. -/
theorem clique_constrained (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    picked k V G ↔ ∃ X, (∀ i, lev X (inputWords k V G i) ≤ k+1) ∧
      ∑ i, lev (inputWords k V G i) X ≤ costBound k V G := by
  constructor
  · intro yes
    obtain ⟨l,x,h⟩ := (median_reduction k V G hv).mp yes
    obtain ⟨rfl,_⟩ := force_code (l := l) (x := x) (G := G) (V := V)
      (le_trans (Nat.add_le_add_left (Nat.le_add_right _ (pairsOf k).card) _) h)
    refine ⟨spell number (k+1) x,fun i => ?_,?_⟩
    · simpa [inputWords, spell] using lev_max (spell number (k+1) x) (inputWords k V G i)
    rw [word_cost]
    exact Nat.le_sub_of_add_le h
  rintro ⟨X,_,h⟩
  exact (clique_median k V G hv).mpr ⟨X,h⟩

/-- **Theorem C** (`ext:hard`). Passing the required number of tests at radius one less than the input length is equivalent to the selection problem. -/
theorem clique_outliers (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) (hk : 2 ≤ k) :
    picked k V G ↔ ∃ X, (failed (inputWords k V G) (fun _ => k) X).card ≤ omissions k V G := by
  rw [discard_reduction k V G hk hv]
  have u := budget_fits k V G hv
  constructor
  · rintro ⟨l,x,h⟩
    refine ⟨spell number l x,?_⟩
    have := word_count k V G l x
    unfold omissions
    omega
  rintro ⟨X,h⟩
  obtain ⟨x,hx⟩ := decode X
  have cnt := word_count k V G X.length x
  rw [hx] at cnt
  refine ⟨X.length,x,?_⟩
  unfold omissions at h
  omega

end EditRadius
