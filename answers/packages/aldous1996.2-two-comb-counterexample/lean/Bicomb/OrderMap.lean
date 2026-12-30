module

public import Bicomb.OrderWords

@[expose] public noncomputable section

namespace Bicomb

theorem comb_map (l : List ℕ) (σ : ℕ → ℕ) :
    comb (l.map σ) = (comb l).image (fun a => a.image σ) := by
  simp [comb, List.toFinset_map, Finset.image_union, Finset.image_image, Function.comp_def,
    ← List.map_take]

theorem arms_map (l r : List ℕ) (σ : ℕ → ℕ) :
    arms (l.map σ) (r.map σ) = (arms l r).image (fun a => a.image σ) := by
  simp [arms, fork, List.toFinset_map, comb_map, Finset.image_insert, Finset.image_union]

theorem history_map {x : Labels} {w : Word} (hw : w ∈ histories x) (σ : ℕ → ℕ) :
    tree (w.map (Option.map σ)) = (tree w).image (fun a => a.image σ) := by
  obtain ⟨l, r, rfl, _⟩ := history_arms hw
  have e : (markedWord l r).map (Option.map σ) = markedWord (l.map σ) (r.map σ) := by
    simp [markedWord, List.map_reverse, Function.comp_def]
  rw [e, tree_markedWord, tree_markedWord, arms_map]

end Bicomb
