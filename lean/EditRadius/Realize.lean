module

public import EditRadius.Away
public import EditRadius.MedianSearch
public import EditRadius.Fits
public import EditRadius.Minimum

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Theorem D** (`ext:median`). A described optimal placement leads to an optimal candidate. -/
theorem placed_search {I : Type} [Fintype I] {W X : Word} {A : Finset ℕ} {T : I → Word}
    {r : ℕ} {ss : List Slot} {xs : List ℕ} (opt : minimumSum T X)
    (dist : ∀ i, lev (T i) X ≤ r) (insideT : ∀ i, inside A (T i))
    (close : ∀ i, lev W (T i) ≤ 2*r) (mem : ss ∈ templates W T A r)
    (hp : placed W r ∅ 0 ss xs) (h : inst W 0 ss xs = X)
    (guard : guarded W X A r [] 0 ss xs) :
    ∃ Y ∈ medCandidates W T A r, minimumSum T Y := by
  let z := fun i => shortTrace W A (T i)
  let N := nodeFor W r z ss
  have scripts (i : I) : optimumScript W (T i) A (z i) := trace_spec (insideT i)
  have lengths (i : I) : (z i).length ≤ 2*r := (scripts i).2.2.trans_le (close i)
  have size : (startKeys xs).card ≤ r := by
    apply (start_bound xs).trans
    rw [(placed_lengths hp).1]
    exact (listsOf_mem.mp mem).1
  have place (J : Finset Start) (sub : J ⊆ startKeys xs) : placed W r J 0 ss xs :=
    placed_keys hp (fun _ _ _ key => sub key)
  obtain ⟨J, visit, best⟩ := median_search N T (D r) (exponentLimit r) r X opt
    (startKeys xs) size
    (fun J sub => node_fits (z := z) mem (place J sub))
    (fun J sub => h ▸ (node_layout (z := z) (place J sub)).1)
    (fun J sub => (node_layout (z := z) (place J sub)).2)
    (fun J sub i => node_clean (T := T) (z := z) mem (place J sub) h.symm guard i
      (dist i) (scripts i) (lengths i))
  exact ⟨(N J).Y, mem_biUnion.mpr ⟨ss, mem, mem_image.mpr ⟨J, visit, rfl⟩⟩, best⟩

end EditRadius
