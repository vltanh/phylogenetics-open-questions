module

public import EditRadius.Coding

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Theorem C** (`ext:hard`). Every median of the encoded words has the prescribed length and radius. -/
theorem all_medians (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty)
    (X : Word) (opt : minimumSum (inputWords k V G) X) :
    X.length = k+1 ∧ (∀ i, lev X (inputWords k V G i) ≤ k+1) ∧
      ∃ i, lev X (inputWords k V G i) = k+1 := by
  obtain ⟨x, hx⟩ := decode X
  have best (j : ℕ) (y : Text) :
      priced X.length (k+1) x (instanceRows k V G) ≤ priced j (k+1) y (instanceRows k V G) := by
    rw [← word_cost, ← word_cost, hx]
    exact opt _
  have cost (i : instanceRows k V G) :
      edit X.length (k+1) x (rowText i.val) = lev X (inputWords k V G i) := by
    rw [matching_distance number number.injective, hx, inputWords]
  obtain ⟨len, bound⟩ := median_radius k V G hv X.length x best
  obtain ⟨r, hr, far⟩ := exact_radius k V G hv X.length x best
  exact ⟨len, fun i => (cost i).symm.trans_le (bound i.val i.property),
    ⟨r, hr⟩, (cost ⟨r, hr⟩).symm.trans far⟩

end EditRadius
