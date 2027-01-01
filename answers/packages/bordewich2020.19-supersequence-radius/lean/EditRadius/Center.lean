module

public import EditRadius.Feasible

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Lemma 7** (`lem:search`). Exact search for solutions within the radius of a given anchor under the transfer condition. -/
theorem center_search {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t : ℕ)
    (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (lengthOK : ℕ → Prop)
    (bounds : ∀ i, b i ≤ r) (alphabet : ∀ i, inside A (T i))
    (ha : A.Nonempty) (hw : inside A W) (hc : ∀ i, transfers P r W A (T i)) :
    accepts T b t P r W A lengthOK ↔
      ∃ X, lev W X ≤ r ∧ lengthOK X.length ∧ (failed T b X).card ≤ t := by
  constructor
  · rintro ⟨xs,hxs,J,_,s,htr,hl,he⟩
    refine ⟨_,?_,hl,he⟩
    unfold trial at htr
    split at htr
    · rename_i h
      have hs : realizes P r W A xs J s := (Option.some.inj htr) ▸ h.choose_spec
      have hn := (codes_iff ..).mp hxs
      rw [← hs.2.1, profile_length] at hn
      exact ((lev_iff ..).mpr (legal_sound W 0 A s (by simpa using hs.1)).1).trans hn
    · contradiction
  · rintro ⟨X,hX,hl,he⟩
    obtain ⟨a,ha⟩ := ha
    let f := fun c => if c ∈ A then c else a
    have fix : ∀ Y, inside A Y → Y.map f = Y := by
      intro Y hY
      calc
        Y.map f = Y.map id := List.map_congr_left fun c hc => ite_eq_left (hY c hc)
        _ = Y := List.map_id Y
    have insideX : inside A (X.map f) := by
      intro c hc
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
      by_cases hd : d ∈ A <;> simp [f,hd,ha]
    have hr := (lev_map f W X).trans hX
    rw [fix W hw] at hr
    have sub : failed T b (X.map f) ⊆ failed T b X := by
      intro i hi
      have bound := lev_map f X (T i)
      rw [fix _ (alphabet i)] at bound
      exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hi).2).trans_le bound⟩
    obtain ⟨s,hs,hwrt,hslen⟩ := legal_complete W (X.map f) 0 A insideX
    rw [zero_add] at hs
    apply finds_profile T b t P r W A lengthOK bounds alphabet hc s hs _ (hslen.trans_le hr)
    · simpa [hwrt] using hl
    · rw [hwrt]
      exact (card_le_card sub).trans he
    · rw [hwrt, hslen]

/-- **Proposition 17** (`prop:outliers`). Trying more anchors than exceptions includes an anchor accepted by any feasible word. -/
theorem center_any {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (P : I → Grid) (lengthOK : ℕ → Prop)
    (bounds : ∀ i, b i ≤ r) (alphabet : ∀ i, inside A (T i))
    (ha : A.Nonempty) (hc : ∀ i j, transfers (P i) r (T i) A (T j))
    (C : Finset I) (hcand : t < C.card) :
    (∃ i ∈ C, accepts T b t (P i) r (T i) A lengthOK) ↔
      ∃ X, lengthOK X.length ∧ (failed T b X).card ≤ t := by
  constructor
  · rintro ⟨i,_,hi⟩
    obtain ⟨X,_,hl,he⟩ := (center_search T b t (P i) r (T i) A lengthOK bounds alphabet
      ha (alphabet i) (hc i)).mp hi
    exact ⟨X,hl,he⟩
  · rintro ⟨X,hl,he⟩
    have miss : ¬ C ⊆ failed T b X := fun h => hcand.not_ge ((card_le_card h).trans he)
    obtain ⟨i, hi, hgood⟩ := not_subset.mp miss
    refine ⟨i,hi,(center_search T b t (P i) r (T i) A lengthOK bounds alphabet
      ha (alphabet i) (hc i)).mpr ⟨X,?_,hl,he⟩⟩
    rw [lev_symm]
    apply le_trans _ (bounds i)
    exact le_of_not_gt fun h => hgood (mem_filter.mpr ⟨mem_univ _, h⟩)

end EditRadius
