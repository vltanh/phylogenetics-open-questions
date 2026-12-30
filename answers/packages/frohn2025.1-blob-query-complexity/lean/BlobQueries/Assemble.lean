module

public import BlobQueries.ReconstructDefs
public import BlobQueries.Hierarchy
public import BlobQueries.Probe

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

variable {F : H → Tree α} {Y A B i j k : Finset α} {P : Finset (Finset α)} {r x : α}
variable {O : QuartetRequest α → Answer} {G : Finset (Finset α)}

theorem scan_spec [Policy α] [Nonempty H] (hx : x ∉ Y) (hr : r ∈ Y) (ho : Exact F O)
    (vs : List (Finset α)) (hnd : vs.Nodup)
    (hvs : ∀ A ∈ vs, A ∈ pivots r (consensus F Y)) :
    let R := evalOracle O (scan x r Y (consensus F Y) vs)
    (∀ i, i ∈ R.value ↔
      (∃ A ∈ vs, i ∈ branches Y (consensus F Y) A) ∧ enlarged F Y x i) ∧
    (∀ q ∈ R.queries, q.Valid) ∧ 2 * R.queries.length ≤
      3 * ∑ A ∈ vs.toFinset, ((branches Y (consensus F Y) A).card - 2) := by
  induction vs with
  | nil => simp [scan, evalOracle]
  | cons A vs ih =>
    obtain ⟨han, hd⟩ := List.nodup_cons.mp hnd
    obtain ⟨hm, hv, hq⟩ := ih hd (fun a ha => hvs a (.tail _ ha))
    obtain ⟨hm', hv', hq'⟩ := winner_spec
      (branches_fan hr (hvs A (.head _))) hx ho r
    simp only [scan, evalOracle_bind, evalOracle, List.append_nil, List.length_append,
      List.toFinset_cons, sum_insert (show A ∉ vs.toFinset by simpa using han)]
    refine ⟨?_, ?_, by omega⟩
    · intro i
      simp only [mem_union, hm, hm', List.mem_cons, or_and_right, exists_or,
        exists_eq_left]
    · exact fun q hq => (List.mem_append.mp hq).elim (hv' q) (hv q)

theorem mem_leaves (ha : A.Nonempty) (hs : A ⊆ Y) (hl : A.card ≤ 1) :
    A ∈ leaves Y := by
  have hpos := card_pos.mpr ha
  obtain ⟨z, rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
  exact mem_image.mpr ⟨z, hs (mem_singleton_self _), rfl⟩

theorem leaves_cut (F : H → Tree α) (hk : 2 ≤ Y.card) (ha : A ∈ leaves Y) : Cut F Y A := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
  exact cut_leaf F hz hk

theorem seed_consensus (F : H → Tree α) {s : α} (hrs : r ≠ s) :
    leaves {r,s} = consensus F {r,s} := by
  ext A
  rw [mem_consensus]
  have hk := card_pair hrs
  refine ⟨leaves_cut F hk.ge, fun h => mem_leaves h.pos h.sub ?_⟩
  have hlt := card_lt_card (show A ⊂ ({r,s} : Finset α) from
    ⟨h.sub, sdiff_nonempty.mp h.neg⟩)
  omega

theorem Cut.restrict (ha : Cut F (insert x Y) A) (hx : x ∉ A)
    (hb : 2 ≤ (insert x Y \ A).card) : Cut F Y A where
  sub := by
    intro z hz
    exact (mem_insert.mp (ha.sub hz)).resolve_left (fun e => hx (e ▸ hz))
  pos := ha.pos
  neg := by
    obtain ⟨z, hz, hn⟩ := exists_mem_ne hb x
    obtain ⟨ht, hu⟩ := mem_sdiff.mp hz
    exact ⟨z, mem_sdiff.mpr ⟨(mem_insert.mp ht).resolve_left hn, hu⟩⟩
  evidence h := by
    obtain ⟨S, hs, hw⟩ := ha.evidence h
    exact ⟨S, hs, fun z hz => hw z (mem_insert_of_mem hz)⟩

theorem side_completeness (hr : r ∈ Y)
    (hg : ∀ i, i ∈ G ↔ (∃ A ∈ pivots r (consensus F Y),
      i ∈ branches Y (consensus F Y) A) ∧ enlarged F Y x i)
    (ha : Cut F (insert x Y) A) (hx : x ∉ A) (hl : 2 ≤ A.card)
    (hb : 2 ≤ (insert x Y \ A).card) :
    insert x Y \ A ∈ G.image (insert x) := by
  have hm := cut_as_branch hr (ha.restrict hx hb) hl
  have he := insert_sdiff_of_notMem Y hx
  exact mem_image.mpr ⟨Y \ A, (hg _).mpr ⟨hm, by
    unfold enlarged
    rw [← he]
    exact ha.opposite⟩, he.symm⟩

theorem assemble_eq (hx : x ∉ Y) (hr : r ∈ Y) (hk : 2 ≤ Y.card)
    (hg : ∀ i, i ∈ G ↔ (∃ A ∈ pivots r (consensus F Y),
      i ∈ branches Y (consensus F Y) A) ∧ enlarged F Y x i) :
    assemble x Y G = consensus F (insert x Y) := by
  have hle : 2 ≤ (insert x Y).card := by rw [card_insert_of_notMem hx]; omega
  have sound {B} (hb : B ∈ leaves (insert x Y) ∪ G.image (insert x)) :
      Cut F (insert x Y) B := by
    rcases mem_union.mp hb with h | h
    · exact leaves_cut F hle h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact ((hg i).mp hi).2
  ext A
  rw [mem_consensus]
  constructor
  · intro hm
    rcases mem_union.mp hm with h | h
    · exact sound h
    obtain ⟨B, hb, rfl⟩ := mem_image.mp h
    exact (sound hb).opposite
  · intro ha
    let B := insert x Y \ A
    have e : insert x Y \ B = A := Finset.sdiff_sdiff_eq_self ha.sub
    by_cases hl : 2 ≤ A.card
    · by_cases hb : 2 ≤ B.card
      · by_cases hxa : x ∈ A
        · have hn : x ∉ B := fun h => (mem_sdiff.mp h).2 hxa
          have h := side_completeness hr hg ha.opposite hn hb (by rw [e]; exact hl)
          rw [e] at h
          exact mem_union_left _ (mem_union_right _ h)
        exact mem_union_right _ (mem_image.mpr ⟨B, mem_union_right _
          (side_completeness hr hg ha hxa hl hb), e⟩)
      exact mem_union_right _ (mem_image.mpr ⟨B, mem_union_left _
        (mem_leaves ha.opposite.pos ha.opposite.sub (show B.card ≤ 1 by omega)), e⟩)
    exact mem_union_left _ (mem_union_left _ (mem_leaves ha.pos ha.sub (by omega)))

/-- `lem:assemble` All incident votes reconstruct the extended consensus with valid requests. -/
theorem addLeaf_spec [Policy α] [Nonempty H] (hx : x ∉ Y) (hr : r ∈ Y) (hk : 2 ≤ Y.card)
    (ho : Exact F O) :
    let R := evalOracle O (addLeaf x r Y (consensus F Y))
    R.value = consensus F (insert x Y) ∧
      (∀ q ∈ R.queries, q.Valid) ∧ 2 * R.queries.length ≤ 3 * (Y.card - 2) := by
  obtain ⟨hm, hv, hq⟩ := scan_spec hx hr ho _ (Policy.nodup (pivots r (consensus F Y)))
    (fun _ ha => Policy.mem.mp ha)
  simp only [addLeaf, evalOracle_bind, evalOracle, List.append_nil]
  simp only [Policy.mem, order_set] at hm hq
  exact ⟨assemble_eq hx hr hk hm, hv, hq.trans (Nat.mul_le_mul_left _ (degree_budget F hr hk))⟩

end BlobQueries.Consensus
