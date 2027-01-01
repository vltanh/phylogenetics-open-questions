module

public import EditRadius.Far
public import EditRadius.Minimum

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Lemma 23** (`lem:eligible`). Every event of a shortest script for a median within the distance bounds lies in an eligible segment. -/
theorem median_segments {I : Type} [Fintype I] [Nonempty I] {W X : Word} {T : I → Word}
    {A : Finset ℕ} {r : ℕ} {s : List Event} {z : I → List Event}
    (opt : minimumSum T X) (dist : ∀ i, lev (T i) X ≤ r)
    (hs : optimumScript W X A s) (size : s.length ≤ r)
    (hz : ∀ i, optimumScript W (T i) A (z i)) (sz : ∀ i, (z i).length ≤ 2*r) :
    ∀ e ∈ s, seg W r e.pos ∈ eligibleSegments W r z := by
  intro e he
  obtain ⟨legalS,rfl,best⟩ := hs
  obtain ⟨Y,g,hg,price,save⟩ := remove_remote he legalS best size
  apply eligible_of_half
  apply group_support T (write 0 W s) Y _
    (univ.filter fun i => tile W r e ∈ bySegment W r (z i)) g hg price
  · intro i hi
    have miss : tile W r e ∉ bySegment W r (z i) :=
      fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    have close := dist i
    rw [lev_symm,← (hz i).2.1] at close
    rw [← (hz i).2.1]
    exact save _ (hz i).1 (sz i) close miss
  · intro Z
    simpa only [lev_symm (write 0 W s),lev_symm Z] using opt Z

end EditRadius
