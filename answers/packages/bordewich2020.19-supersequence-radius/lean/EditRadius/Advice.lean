module

public import EditRadius.Explore
public import EditRadius.Layer
public import EditRadius.Cuts

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- A row view uses at most the first `2*r` events of a shortest script. -/
theorem view_count (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (X : Word) :
    (view P r W A X).card ≤ querySize r := by
  unfold view
  split
  · exact query_count P r _ (by simp)
  · simp

private theorem sample_bound {I : Type} (t : ℕ) (S : Finset I) :
    (sampleRows t S).card ≤ t+1 := by
  unfold sampleRows
  split
  · rename_i h
    exact (exists_subset_card_eq (show t+1 ≤ S.card from h)).choose_spec.2.le
  · simp

/-- In `lem:advise`, adding the sampled view bounds controls the number of suggested keys. -/
theorem advice_count {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t : ℕ)
    (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (xs : List (Shape r)) (J : Finset Key) :
    (advice T b t P r W A xs J).card ≤ (t+1)*querySize r := by
  unfold advice
  split
  · simp
  · refine (card_biUnion_le_card_mul _ _ (querySize r) ?_).trans
      (Nat.mul_le_mul_right _ (sample_bound ..))
    intro i _
    exact (card_le_card sdiff_subset).trans (view_count P r W A (T i))

/-- An accepting row's view covers its whole shortest script. Its cut certificate
transfers the budget to a trial with the same profile and the required keys. -/
theorem preserves_budget (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ)
    (X : Word) (hx : inside A X) (hc : cuts P r W A X) (s y : List Event)
    (hs : legal W.length A 0 s) (hopt : s.length = lev W (write 0 W s)) (hlen : s.length ≤ r)
    (hy : legal W.length A 0 y) (hp : profile P r W none s = profile P r W none y)
    (hk : traceKeys P 0 s ∩ view P r W A X ⊆ traceKeys P 0 y)
    (d : ℕ) (hd : d ≤ r) (he : lev (write 0 W s) X ≤ d) :
    lev (write 0 W y) X ≤ d := by
  have ex : ∃ z, optimumScript W X A z := by
    simpa only [optimumScript, Nat.zero_add] using legal_complete W X 0 A hx
  have hz : ex.choose.length ≤ 2*r := by
    rw [ex.choose_spec.2.2]
    have := lev_triangle W (write 0 W s) X
    omega
  rw [view, dite_eq_left ex, List.take_of_length_le hz] at hk
  have transfer := hc s y ex.choose hs hopt hlen hy ex.choose_spec hz hp hk d hd
    ((lev_iff ..).mp he)
  exact (lev_iff ..).mpr (transport_cost transfer)

end EditRadius
