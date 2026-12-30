module

public import BlobQueries.OracleDefs
public import BlobQueries.Network

@[expose] public section

noncomputable section

namespace BlobQueries.Network

open Finset

variable {α V : Type} [DecidableEq V] {N : Model α V}


open Consensus

omit [DecidableEq V] in
theorem quartet_exclusive {H : Type} [Nonempty H] {F : H → Tree α} {a b c d : α}
    (hq : Quartet F a b c d) : ¬Quartet F a c b d := by
  intro h'
  obtain ⟨h⟩ := ‹Nonempty H›
  obtain ⟨S, hs, sa, sb, sc, sd⟩ := hq h
  obtain ⟨T, ht, ta, tc, tb, td⟩ := h' h
  rcases (F h).nested hs ht sa ta sd td with st | ts
  · exact tb (st sb)
  exact sc (ts tc)

omit [DecidableEq V] in
theorem swap_last {H : Type} {F : H → Tree α} {a b c d : α}
    (hq : Quartet F a b c d) : Quartet F a b d c := by
  intro h
  obtain ⟨S, hs, sa, sb, sc, sd⟩ := hq h
  exact ⟨S, hs, sa, sb, sd, sc⟩

variable [DecidableEq α] [Fintype α] [Fintype V]

theorem oracle_pattern {a b c d : α} (N : Model α V)
    (h : (QuartetRequest.mk a b c d).Valid) :
    (N.oracle ⟨a,b,c,d⟩ = .first ↔ N.Resolved a b c d) ∧
    (N.oracle ⟨a,b,c,d⟩ = .second ↔ N.Resolved a c b d) ∧
    (N.oracle ⟨a,b,c,d⟩ = .third ↔ N.Resolved a d b c) := by
  classical
  have h' : (QuartetRequest.mk a c b d).Valid := by
    simp [QuartetRequest.Valid] at h ⊢
    exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2⟩, ⟨Ne.symm h.2.1.1, h.2.2⟩, h.2.1.2⟩
  have h'' : (QuartetRequest.mk a d b c).Valid := by
    simp [QuartetRequest.Valid] at h ⊢
    exact ⟨⟨h.1.2.2, h.1.1, h.1.2.1⟩, ⟨Ne.symm h.2.1.2, Ne.symm h.2.2⟩, h.2.1.1⟩
  by_cases hb : N.Resolved a b c d
  · have hq := (resolved_iff N h).mp hb
    have hn := (resolved_iff N h').not.mpr (quartet_exclusive hq)
    have hm := (resolved_iff N h'').not.mpr (quartet_exclusive (swap_last hq))
    simp [Model.oracle, hb, hn, hm]
  by_cases hc : N.Resolved a c b d
  · have hq := (resolved_iff N h').mp hc
    have hm := (resolved_iff N h'').not.mpr (fun e =>
      quartet_exclusive (swap_last hq) (swap_last e))
    simp [Model.oracle, hb, hc, hm]
  by_cases hd : N.Resolved a d b c <;> simp [Model.oracle, hb, hc, hd]

theorem Model.oracle_honest (N : Model α V) : N.Honest N.oracle where
  first h := (oracle_pattern N h).1
  second h := (oracle_pattern N h).2.1
  third h := (oracle_pattern N h).2.2

theorem sides_consensus (N : Model α V) (Y : Finset α) :
    N.sides Y = consensus N.family Y := by
  ext A
  rw [mem_consensus, ← split_iff]
  simp only [Model.sides, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.sub, h⟩⟩

/-- `thm:network` The canonical ancestor-graph oracle gives the reduced split system within the quadratic cap. -/
theorem network_queries [Policy α] (N : Model α V) (r s : α) (xs : List α)
    (hnd : (r :: s :: xs).Nodup) :
    let R := evalOracle N.oracle (reconstruct r s xs)
    R.value = N.sides (r :: s :: xs).toFinset ∧
      (∀ q ∈ R.queries, q.Valid) ∧ R.queries.length ≤ (xs.length - 1) * (3 * xs.length - 1) / 4 := by
  obtain ⟨hm, hv, hq⟩ := reconstruct_spec N.oracle_honest.exact r s xs hnd
  exact ⟨hm.trans (sides_consensus _ _).symm, hv,
    by simpa only [budget, show xs.length + 2 - 3 = xs.length - 1 by omega,
      show 3 * (xs.length + 2) - 7 = 3 * xs.length - 1 by omega] using hq⟩

end BlobQueries.Network
