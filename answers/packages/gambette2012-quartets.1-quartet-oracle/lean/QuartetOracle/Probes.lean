module

public import QuartetOracle.ProjectionDefs

@[expose] public section

namespace QuartetOracle

theorem transcript {R B O : Type} [DecidableEq R]
    (T : ProbeTree R B O) (x y : R → B)
    (h : ∀ r ∈ T.rows x, x r = y r) :
    T.answer x = T.answer y := by
  induction T with
  | stop => rfl
  | ask r next ih =>
    have v := h r (Finset.mem_insert_self _ _)
    simp only [ProbeTree.answer, ← v]
    exact ih (x r) fun s hs => h s (Finset.mem_insert_of_mem hs)

theorem read_regions {I R : Type} [Fintype I] (change : I → R → Prop)
    (reads : Finset R) (hit : probeRegions change reads)
    (apart : ∀ i j r, change i r → change j r → i = j) :
    Fintype.card I ≤ reads.card := by
  unfold probeRegions at hit
  choose f hf using hit
  have m : Set.MapsTo f ↑(Finset.univ : Finset I) ↑reads := fun i _ => (hf i).1
  refine (Finset.card_univ.symm).trans_le (Finset.card_le_card_of_injOn f m ?_)
  intro i _ j _ h
  exact apart i j (f j) (h ▸ (hf i).2) (hf j).2

theorem probe_bound {I R B O : Type} [Fintype I] [DecidableEq R]
    (T : ProbeTree R B O) (x : R → B) (variants : I → R → B)
    (different : ∀ i, T.answer x ≠ T.answer (variants i))
    (apart : ∀ i j r, x r ≠ variants i r → x r ≠ variants j r → i = j) :
    Fintype.card I ≤ (T.rows x).card := by
  classical
  apply read_regions (fun i r => x r ≠ variants i r) (T.rows x) _ apart
  intro i
  by_contra! h
  exact different i (transcript _ _ _ h)

end QuartetOracle
