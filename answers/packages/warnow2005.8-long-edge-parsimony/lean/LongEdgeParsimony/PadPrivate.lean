module

public import LongEdgeParsimony.PadEdges

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

variable {M q b : ℕ}


theorem pad_ok (L : Layout M b) (x : Bits b) (P : Padding M q) (d : ℕ)
    (h : WordOK (CoreWord L x ++ PadWord P d)) :
    GoodPad P ∧ Function.Surjective (residue P d) := by
  apply pad_nodup
  have hn := h.1
  rw [List.map_append, List.nodup_append] at hn
  exact hn.2.1

theorem pad_disjoint (L : Layout M b) (x : Bits b) (P : Padding M q) (d : ℕ)
    (h : WordOK (CoreWord L x ++ PadWord P d)) :
    Disjoint (allFeatures L) (touches (PadEnds P)) := by
  have hn := h.1
  rw [List.map_append, List.nodup_append] at hn
  apply disjoint_left.mpr
  intro f hf hf'
  obtain ⟨⟨i,a,c⟩,_,rfl⟩ := mem_image.mp hf
  obtain ⟨e,he⟩ := (mem_filter.mp hf').2
  obtain ⟨hp,hf⟩ := mem_inter.mp he
  refine hn.2.2 e.1 ?_ e.1 ?_ rfl
  · change e ∈ Feature L i a c at hf
    obtain ⟨t,ht⟩ := core_front L x i.succ
    rw [feature_form] at hf
    rw [core_block _ _ i,show corePost L x (i.val+1) = _ from ht]
    rcases mem_insert.mp hf with hf|hf
    · cases a <;> simp [hf,guardEnd]
    · simp [mem_singleton.mp hf,locusEnd]
  · rw [pad_word,List.map_append,List.map_cons]
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨⟨i,a⟩,_,rfl⟩ := mem_image.mp hp
      exact List.mem_append_left _ <| List.mem_cons_of_mem _ <|
        List.mem_map.mpr ⟨_,in_track P d (pad_ok L x P d h).2 i,rfl⟩
    rcases mem_insert.mp hp with hp|hp
    · simp [hp]
    · simp [mem_singleton.mp hp]

theorem pad_private (P : Padding M q) (h : GoodPad P) (ho : Odd q)
    (d k : ℕ) (hd : d < q) (hk : k < q)
    (g r : Genome M) (s t : List (Signed M)) (hg : g.val = s ++ PadWord P d)
    (hr : r.val = t ++ PadWord P k) (f : Adjacency M)
    (hf : (PadEnds P ∩ f).Nonempty) (hfg : f ∈ Adj g) (hfr : f ∈ Adj r) :
    d = k :=
  pad_step_unique P h ho d k hd hk f (pad_chain P d g s hg f hfg hf)
    (pad_chain P k r t hr f hfr hf)

theorem pad_change (P : Padding M q) (h : GoodPad P) (ho : Odd q)
    (d k : ℕ) (hd : d < q) (hk : k < q) (hne : d ≠ k)
    (g r : Genome M) (s t : List (Signed M)) (hg : g.val = s ++ PadWord P d)
    (hr : r.val = t ++ PadWord P k) :
    q+1 ≤ (touches (PadEnds P) ∩ (Adj g \ Adj r)).card := by
  have hcover := endpoint_cover g (PadEnds P)
  rw [pad_card P h] at hcover
  apply le_trans (Nat.le_of_mul_le_mul_left hcover (by decide))
  apply card_le_card
  intro f hf
  obtain ⟨he,hf⟩ := mem_filter.mp hf
  exact mem_inter.mpr ⟨he,mem_sdiff.mpr ⟨hf,fun hfr =>
    hne (pad_private P h ho d k hd hk g r s t hg hr f (mem_filter.mp he).2 hf hfr)⟩⟩

end LongEdgeParsimonyProof
