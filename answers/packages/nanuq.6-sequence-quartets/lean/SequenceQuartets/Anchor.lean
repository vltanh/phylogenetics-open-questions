module

public import SequenceQuartets.GraphDefs
public import Nanuq.ConcordanceFactors.Proposition9

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

omit [Fintype V] [Fintype X] in
private theorem cluster_in_blob (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    {v h : V} (hh : N.graph.blobSetoid v h) (hh₂ : 2 ≤ N.graph.indegree h)
    {Y : Finset X} (hY : Y.card = 3)
    (hd : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ¬ BlockWalk N v (N.leaf x) (N.leaf y)) :
    ∃ e, N.graph.blobSetoid v (N.graph.target e) ∧
      (below N Y (N.graph.target e)).card = 2 := by
  obtain ⟨T, hT, ht⟩ := exists_top hN v
  have h2 : 2 ≤ (below N Y T).card := by
    have hmiss : (Y.filter fun x => ¬ N.graph.Reaches T (N.leaf x)).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro x hx y hy
      rw [mem_filter] at hx hy
      by_contra hne
      exact (reaches_top_of_not_blockWalk hN ht (hd x hx.1 y hy.1 hne)).elim hx.2 hy.2
    have := card_filter_add_card_filter_not (s := Y) (fun x => N.graph.Reaches T (N.leaf x))
    unfold below
    omega
  rcases h2.eq_or_lt with he | h3
  · have hnr : N.root ≠ T := by
      rintro rfl
      have hf : below N Y N.root = Y := by
        ext x
        simp only [mem_below, hN.root_reaches, and_true]
      rw [hf, hY] at he
      contradiction
    obtain ⟨e, _, het, _⟩ :=
      ((isDeletion_empty hN).root_reachesOff hN T).exists_last hnr
    exact ⟨e, het.symm ▸ hT, by rw [het, he]⟩
  obtain ⟨u, ⟨hu, hu3⟩, hmin⟩ := exists_sink hN
    (S := {u | N.graph.blobSetoid v u ∧ 3 ≤ (below N Y u).card}) ⟨T, hT, h3⟩
  let out := univ.filter fun e : E => N.graph.source e = u
  have hout : out.card ≤ 2 := by
    have h := outdegree_le_two_of_isBinary hN hBin u
    rw [DirectedMultigraph.outdegree] at h
    have he : {e | N.graph.source e = u} = (out : Set E) := by ext e; simp [out]
    rwa [he, Set.ncard_coe_finset] at h
  have hsub : below N Y u ⊆ out.biUnion (fun e => below N Y (N.graph.target e)) := by
    intro x hx
    rw [mem_below] at hx
    rcases Relation.ReflTransGen.cases_head hx.2 with he | ⟨w, ⟨e, hes, rfl⟩, hw⟩
    · exact absurd (he ▸ hu) (leaf_not_sameBlob hN hh hh₂ x)
    · exact mem_biUnion.mpr ⟨e, by simp [out, hes], mem_below.mpr ⟨hx.1, hw⟩⟩
  by_contra! hn
  have hsmall : ∀ e ∈ out, (below N Y (N.graph.target e)).card ≤ 1 := by
    intro e he
    have hes : N.graph.source e = u := (mem_filter.mp he).2
    by_cases hw : N.graph.blobSetoid v (N.graph.target e)
    · have hlt : (below N Y (N.graph.target e)).card < 3 := by
        by_contra! hhi
        exact hmin _ ⟨hw, hhi⟩ (.single ⟨e, hes, rfl⟩)
      have := hn e hw
      omega
    · have hb : N.graph.underlying.IsBridge e := by
        by_contra hnb
        exact hw (sameBlob_trans (hes.symm ▸ hu) (sameBlob_of_not_isBridge hnb))
      refine card_le_one.mpr ?_
      intro x hx y hy
      rw [mem_below] at hx hy
      by_contra hne
      exact hd x hx.1 y hy.1 hne (blockWalk_of_both_below
        (fun w hw => not_sameBlob_of_reaches_exit hN hb (hes.symm ▸ hu) hw) hx.2 hy.2)
  have hlow := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ 1 hsmall)
  omega

/-- Every quartet in a binary level-one network has a rooted triple fixed by an arc. -/
theorem anchor_exists (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    {q : Finset X} (hq : q.card = 4) : Anchor N q := by
  by_cases ht : IsTreelike N q
  · obtain ⟨s, hs, hcut⟩ := ht
    obtain ⟨P, hP, e, hd, hn⟩ := RootedNetwork.exists_separating_arc hN hcut
    obtain ⟨z, hz⟩ : (s.taxa \ P).Nonempty := card_pos.mp (by
      rw [s.card_of_mem (s.sdiff_mem hP)]
      decide)
    rw [← mem_treesOn.mp hs]
    obtain ⟨hzq, hnz⟩ := mem_sdiff.mp hz
    exact ⟨P, s.subset_taxa hP, s.card_of_mem hP, z, hzq, e, hd, hn z hzq hnz⟩
  obtain ⟨v, h, hh, hh₂, hd, a, ⟨ha, _⟩, hu⟩ :=
    exists_cycle_of_not_isTreelike hN hBin hLevel hq ht
  have hY : (q.erase a).card = 3 := by rw [card_erase_of_mem ha, hq]
  obtain ⟨e, he, hpair⟩ := cluster_in_blob hN hBin hh hh₂ hY
    (fun x hx y hy => hd x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
  let P := below N (q.erase a) (N.graph.target e)
  have hsub : P ⊆ q.erase a := filter_subset _ _
  obtain ⟨z, hz⟩ : (q.erase a \ P).Nonempty := card_pos.mp (by
    rw [card_sdiff_of_subset hsub, hY, show P.card = 2 from hpair]
    decide)
  obtain ⟨hzY, hzP⟩ := mem_sdiff.mp hz
  refine ⟨P, hsub.trans (erase_subset _ _), hpair, z, mem_of_mem_erase hzY, e, ?_,
    fun hbelow => hzP (mem_below.mpr ⟨hzY, hbelow⟩)⟩
  intro x hx
  obtain ⟨hxY, hxr⟩ := mem_below.mp hx
  exact not_avoidingReach_of_blob hN hLevel hh hh₂ he hxr
    (fun hr => (mem_erase.mp hxY).1 (hu x ⟨mem_of_mem_erase hxY, hr⟩))

end SequenceQuartets
