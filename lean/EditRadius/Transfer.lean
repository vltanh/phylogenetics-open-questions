module

public import EditRadius.Rolling

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Proposition 6** (`prop:transfer`). The observed keys and profile transfer an accepting comparison to a legal trial script. -/
theorem transfer_distance {W : Word} {A : Finset ℕ} {r : ℕ} {s t z : List Event}
    (hs : legal W.length A 0 s) (ht : legal W.length A 0 t)
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (opt : s.length = lev W (write 0 W s)) (size : s.length ≤ r)
    (hp : profile (partitionGrid W r) r W none s = profile (partitionGrid W r) r W none t)
    (hk : traceKeys (partitionGrid W r) 0 s ∩ query (partitionGrid W r) r z ⊆
      traceKeys (partitionGrid W r) 0 t)
    (d : lev (write 0 W s) (write 0 W z) ≤ r) :
    lev (write 0 W t) (write 0 W z) ≤ lev (write 0 W s) (write 0 W z) := by
  obtain ⟨v, rfl, rfl, ok⟩ := pair_up hs ht size hp hk
  simp only [List.length_map] at size opt
  obtain ⟨w, sub, fix, saving⟩ := reduce_segments ok hs hz sz opt size d
  have short := sub.length_le
  have source := legal_sublist (sub.map Prod.fst) hs
  have target := legal_sublist (sub.map Prod.snd) ht
  have close := Nat.le_of_add_le_add_right ((Nat.add_le_add_left short _).trans saving)
  have cost := fixed_segments_cost (coupled_sub ok sub) fix source target hz sz
    (short.trans size) (close.trans d)
  have restore := sub_cost (sub.map Prod.snd) ht
  simp only [List.length_map] at restore
  apply (lev_triangle _ (write 0 W (rights w)) _).trans
  rw [lev_symm _ (write 0 W (rights w))]
  simp only [lefts, rights] at cost saving ⊢
  omega

/-- **Proposition 6** (`prop:transfer`). Budget transfer for the greedy partition of any anchor. -/
theorem anchor_transfers (W : Word) (A : Finset ℕ) (r : ℕ) (X : Word) :
    transfers (partitionGrid W r) r W A X := by
  intro s t z hs opt size ht hz sz hp hk b hb path
  obtain ⟨legalZ, rfl, _⟩ := hz
  have d := (lev_iff ..).mpr path
  exact (lev_iff ..).mp ((transfer_distance hs ht legalZ sz opt size hp hk (d.trans hb)).trans d)

end EditRadius
