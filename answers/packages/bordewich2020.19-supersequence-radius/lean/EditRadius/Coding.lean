module

public import EditRadius.Matching
public import EditRadius.Discard

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem decode (W : Word) : ∃ x : Text, spell number W.length x = W := by
  refine ⟨fun i => number.symm (W[i]?.getD 0), List.ext_getElem (by simp [spell]) ?_⟩
  intro i _ hi
  simp [spell, List.getElem?_eq_getElem hi]

theorem word_cost (k : ℕ) (V : Finset ℕ) (G : Edges) (l : ℕ) (x : Text) :
    ∑ i, lev (inputWords k V G i) (spell number l x) =
      priced l (k+1) x (instanceRows k V G) := by
  rw [priced, sum_subtype (p := fun i => i ∈ instanceRows k V G) _ (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro i _
  rw [inputWords, lev_symm, matching_distance number number.injective]

theorem word_count (k : ℕ) (V : Finset ℕ) (G : Edges) (l : ℕ) (x : Text) :
    (failed (inputWords k V G) (fun _ => k) (spell number l x)).card +
      ballCount l (k+1) x (instanceRows k V G) = (instanceRows k V G).card := by
  let p := fun i => k < edit l (k+1) x (rowText i)
  have count : (failed (inputWords k V G) (fun _ => k) (spell number l x)).card =
      ((instanceRows k V G).filter p).card := by
    have eq := sum_subtype (p := fun i => i ∈ instanceRows k V G) (F := inferInstance)
      (instanceRows k V G) (fun _ => Iff.rfl) (fun i => if p i then (1 : ℕ) else 0)
    simpa only [sum_boole, Nat.cast_id, p, failed, inputWords,
      matching_distance number number.injective] using! eq.symm
  rw [count]
  simpa [p, ballCount, Nat.lt_succ_iff] using
    card_filter_add_card_filter_not (s := instanceRows k V G) p

end EditRadius
