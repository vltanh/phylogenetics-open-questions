module

public import EditRadius.Transfer
public import EditRadius.CenterCost

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Main theorem** (`thm:main`). Exact center search with row budgets, a length predicate and fewer exceptions than tried anchors. -/
theorem center_iff {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (lengthOK : ℕ → Prop) (bounds : ∀ i, b i ≤ r)
    (alphabet : ∀ i, inside A (T i)) (ha : A.Nonempty) (C : Finset I) (hc : t < C.card) :
    searches T b t r A lengthOK C ↔
      ∃ X, lengthOK X.length ∧ (failed T b X).card ≤ t := by
  exact center_any T b t r A (fun i => partitionGrid (T i) r) lengthOK bounds alphabet ha
    (fun i j => anchor_transfers (T i) A r (T j)) C hc

/-- **Main theorem** (`thm:main`). An accepted center search gives a word in the chosen alphabet meeting the length and failure bounds. -/
theorem center_alphabet {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (lengthOK : ℕ → Prop) (bounds : ∀ i, b i ≤ r)
    (alphabet : ∀ i, inside A (T i)) (ha : A.Nonempty) (C : Finset I) (hc : t < C.card) :
    searches T b t r A lengthOK C ↔
      ∃ X, inside A X ∧ lengthOK X.length ∧ (failed T b X).card ≤ t := by
  constructor
  · rintro ⟨i,_,xs,_,J,_,s,htr,hl,he⟩
    unfold trial at htr
    split at htr
    · rename_i h
      have hs : realizes (partitionGrid (T i) r) r (T i) A xs J s :=
        (Option.some.inj htr) ▸ h.choose_spec
      exact ⟨_,(legal_sound (T i) 0 A s (by simpa using hs.1)).2 (alphabet i),hl,he⟩
    · contradiction
  · rintro ⟨X,_,hl,he⟩
    exact (center_iff T b t r A lengthOK bounds alphabet ha C hc).mpr ⟨X,hl,he⟩

end EditRadius
