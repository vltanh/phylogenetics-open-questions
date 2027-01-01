module

public import EditRadius.Coding
public import EditRadius.Simple

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Theorem C** (`ext:hard`). The required number of successes fits in the constructed row family. -/
theorem budget_fits (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    enoughRows k V G ≤ (instanceRows k V G).card := by
  have pairs : (pairsOf k).card ≤ k*k := by
    unfold pairsOf
    exact (card_filter_le ..).trans (by simp)
  let E := edgeList k V G
  have enough : k ≤ multiplicity (k+1) E :=
    (Nat.le_succ k).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos E.card)).trans (Nat.le_succ _))
  have pad : k*k ≤ padding (k+1) E := by
    unfold padding
    exact (Nat.mul_le_mul (by omega : k ≤ k+1+1)
      (enough.trans (Nat.le_add_right _ (E.card+1)))).trans (Nat.le_succ _)
  simp only [enoughRows, instanceRows, corpus, votes, card_disjSum, card_product, card_range]
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (card_pos.mpr hv)))
    ((pairs.trans pad).trans (Nat.le_add_left ..))

/-- **Theorem C** (`ext:hard`). The encoded words are distinct, with common length equal to the diameter. -/
theorem hard_shape (k : ℕ) (V : Finset ℕ) (G : Edges) (hk : 2 ≤ k) :
    Function.Injective (inputWords k V G) ∧ (∀ i, (inputWords k V G i).length = k+1) ∧
    (∀ i j, lev (inputWords k V G i) (inputWords k V G j) ≤ k+1) ∧
    ∃ i j, lev (inputWords k V G i) (inputWords k V G j) = k+1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j eq
    apply Subtype.ext
    apply distinct_rows (k+1) (by omega)
    intro p hp
    have same := congrArg (fun w : Word => w[p]?) eq
    simpa [inputWords, spell, hp] using same
  · intro i
    simp [inputWords, spell]
  · intro i j
    rw [inputWords, inputWords, ← matching_distance number number.injective]
    exact diagonal ..
  · let a : Row := .inr (.inr 0)
    let b : Row := .inr (.inr 1)
    have ha : a ∈ instanceRows k V G := by simp [a, instanceRows, corpus, padding]
    have hb : b ∈ instanceRows k V G := by simp [b, instanceRows, corpus, padding]
    refine ⟨⟨a,ha⟩, ⟨b,hb⟩, ?_⟩
    rw [inputWords, inputWords, ← matching_distance number number.injective]
    apply le_antisymm (diagonal ..)
    obtain ⟨u,hu,cost⟩ := optimal (k+1) (k+1) (rowText a) (rowText b)
    have none : exactPairs (rowText a) (rowText b) u = ∅ := by
      simp [exactPairs, a, b, rowText]
    change k+1 ≤ edit (k+1) (k+1) (rowText a) (rowText b)
    rw [cost, expense, none, card_empty]
    have := hu.size.1
    omega

end EditRadius
