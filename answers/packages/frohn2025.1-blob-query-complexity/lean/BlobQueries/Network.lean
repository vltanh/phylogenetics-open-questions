module

public import BlobQueries.Entry
public import BlobQueries.Reconstruct

@[expose] public section

noncomputable section

namespace BlobQueries.Network

open Finset

variable {α V : Type} [DecidableEq V] {N : Model α V}


open Consensus

variable [DecidableEq α] [Fintype α] [Fintype V]
variable {Y A : Finset α} {O : QuartetRequest α → Answer}

theorem split_iff (N : Model α V) (Y A : Finset α) :
    N.Split Y A ↔ Cut N.family Y A :=
  (split_iff_common N Y A).trans (common_iff_cut N Y A)

theorem resolved_iff (N : Model α V) {a b c d : α}
    (h : (QuartetRequest.mk a b c d).Valid) :
    N.Resolved a b c d ↔ Quartet N.family a b c d := by
  simp only [QuartetRequest.Valid, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, not_or, not_false_eq_true, and_true] at h
  obtain ⟨⟨_, hac, had⟩, ⟨hbc, hbd⟩, _⟩ := h
  have hc : c ∉ ({a,b} : Finset α) := by simp [Ne.symm hac, Ne.symm hbc]
  have hd : d ∉ ({a,b} : Finset α) := by simp [Ne.symm had, Ne.symm hbd]
  rw [Model.Resolved, split_iff]
  constructor
  · intro he
    exact he.quartet (by simp) (by simp) (mem_sdiff.mpr ⟨by simp, hc⟩)
      (mem_sdiff.mpr ⟨by simp, hd⟩)
  intro hq
  refine ⟨?_, ⟨a, by simp⟩, ⟨c, mem_sdiff.mpr ⟨by simp, hc⟩⟩, ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx ⊢
    exact hx.imp_right Or.inl
  intro σ
  obtain ⟨S, hs, ha, hb, hc', hd'⟩ := hq σ
  refine ⟨S, hs, fun x hx => ?_⟩
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact iff_of_true ha (by simp)
  · exact iff_of_true hb (by simp)
  · exact iff_of_false hc' hc
  · exact iff_of_false hd' hd

theorem Model.Honest.exact (ho : N.Honest O) : Exact N.family O where
  first h := (ho.first h).trans (resolved_iff N h)
  second {a b c d} h := by
    have hv : (QuartetRequest.mk a c b d).Valid := by
      simp [QuartetRequest.Valid] at h ⊢
      exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2⟩, ⟨Ne.symm h.2.1.1, h.2.2⟩, h.2.1.2⟩
    exact (ho.second h).trans (resolved_iff N hv)
  third {a b c d} h := by
    have hv : (QuartetRequest.mk a d b c).Valid := by
      simp [QuartetRequest.Valid] at h ⊢
      exact ⟨⟨h.1.2.2, h.1.1, h.1.2.1⟩, ⟨Ne.symm h.2.1.2, Ne.symm h.2.2⟩, h.2.1.1⟩
    exact (ho.third h).trans (resolved_iff N hv)

/-- `thm:network` An honest quarnet oracle recovers the oriented bridge splits. -/
theorem recover_network [Policy α] (ho : N.Honest O) (r s : α) (xs : List α)
    (hnd : (r :: s :: xs).Nodup) :
    let R := evalOracle O (reconstruct r s xs)
    (∀ A, A ∈ R.value ↔ N.Split (r :: s :: xs).toFinset A) ∧
    (∀ q ∈ R.queries, q.Valid) ∧
    R.queries.length ≤ budget (xs.length + 2) := by
  obtain ⟨hm, hv, hq⟩ := reconstruct_spec ho.exact r s xs hnd
  refine ⟨fun A => ?_, hv, hq⟩
  rw [hm, mem_consensus, split_iff]

end BlobQueries.Network
