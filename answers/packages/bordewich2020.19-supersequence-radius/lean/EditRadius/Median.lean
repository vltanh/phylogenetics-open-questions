module

public import EditRadius.Realize
public import EditRadius.Eligible
public import EditRadius.Alphabet
public import EditRadius.Cover
public import EditRadius.MedCost

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Theorem D** (`ext:median`). For a nonempty alphabet the template search contains a minimum over all words. -/
theorem find_median {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I) (d : ℕ)
    (ha : A.Nonempty) (insideT : ∀ i, inside A (T i))
    (diam : ∀ i j, lev (T i) (T j) ≤ d) :
    ∃ X ∈ medCandidates (T i₀) T A (2*d), inside A X ∧ minimumSum T X := by
  let : Nonempty I := ⟨i₀⟩
  let W := T i₀
  let z := fun i => shortTrace W A (T i)
  have hz (i : I) : optimumScript W (T i) A (z i) := trace_spec (insideT i)
  have close (i : I) : lev W (T i) ≤ 2*(2*d) := by
    have hi : lev W (T i) ≤ d := diam i₀ i
    omega
  obtain ⟨X,insideX,opt⟩ := minimum_exists T A ha insideT
  have dist := min_bound opt diam
  have hs : optimumScript W X A (shortTrace W A X) := trace_spec insideX
  have size : (shortTrace W A X).length ≤ 2*d := hs.2.2.trans_le (dist i₀)
  have elig := median_segments opt dist hs size hz fun i => (hz i).2.2.trans_le (close i)
  obtain ⟨ss,mem,xs,hp,h,guard⟩ :=
    cover_script hs.1 (insideT i₀) size hs.2.1 elig
  obtain ⟨Y,hy,best⟩ := placed_search opt dist insideT close (ss := ss) mem hp h guard
  exact ⟨Y,hy,candidates_inside (insideT i₀) hy,best⟩

end EditRadius
