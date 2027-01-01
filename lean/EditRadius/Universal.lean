module

public import EditRadius.Types
public import EditRadius.Transfer
public import EditRadius.Minimum

@[expose] public noncomputable section

namespace EditRadius

open Finset

def rowScript (W X : Word) := shortTrace W X.toFinset X

theorem row_script (W X : Word) : optimumScript W X X.toFinset (rowScript W X) := by
  exact trace_spec fun _ hc => List.mem_toFinset.mpr hc

private theorem legal_expand {i j : ℕ} {s : List Event} {A B : Finset ℕ}
    (hs : legal j A i s) (sub : A ⊆ B) : legal j B i s := by
  obtain ⟨events, order⟩ := legal_iff.mp hs
  refine legal_iff.mpr ⟨?_, order⟩
  intro e he
  obtain ⟨lo, hi, action, letters⟩ := events e he
  exact ⟨lo, hi, action, fun c hc => sub (letters c hc)⟩

/-- **Proposition 19** (`prop:sample`). Exchanging the roles of the compared row and the trial transfers a test. -/
theorem sample_transfer {W S T X : Word} {r : ℕ}
    (size : lev W S ≤ 2*r) (hx : lev W X ≤ r) (good : lev S X ≤ r)
    (p : profile (partitionGrid W (2*r)) (2*r) W none (rowScript W S) =
      profile (partitionGrid W (2*r)) (2*r) W none (rowScript W T))
    (keys : traceKeys (partitionGrid W (2*r)) 0 (rowScript W S) ∩
      query (partitionGrid W (2*r)) (2*r) (rowScript W X) ⊆
      traceKeys (partitionGrid W (2*r)) 0 (rowScript W T)) :
    lev T X ≤ lev S X := by
  obtain ⟨hs, ws, ls⟩ := row_script W S
  obtain ⟨ht, wt, _⟩ := row_script W T
  obtain ⟨hz, wz, lz⟩ := row_script W X
  let A := S.toFinset ∪ T.toFinset ∪ X.toFinset
  have s : S.toFinset ⊆ A := subset_union_left.trans subset_union_left
  have t : T.toFinset ⊆ A := subset_union_right.trans subset_union_left
  have z : X.toFinset ⊆ A := subset_union_right
  rw [← wt, ← wz, ← ws]
  refine transfer_distance (legal_expand hs s) (legal_expand ht t) (legal_expand hz z)
    (lz.trans_le (by omega)) (by rw [ws, ls]) (ls.trans_le size) p keys ?_
  rw [ws, wz]
  omega

end EditRadius
