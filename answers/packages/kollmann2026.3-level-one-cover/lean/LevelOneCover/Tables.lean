module

public import LevelOneCover.Backtrack

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma table_eq (d : Y ⊆ N.nodes) : N.table Y = N.deck Y := by
  have e (u : ℕ) : (Y.filter fun v => u ∈ ancestry N.arcs N.nodes.card {v}) = N.cluster Y u := by
    ext z
    rw [mem_filter,mem_cluster]
    refine and_congr_right fun a => ?_
    exact (ancestry_mem (N := N) Subset.rfl (singleton_subset_iff.mpr (d a))
      (by omega)).trans (by simp [Reaches,E])
  simp only [table,e]; rfl

lemma Routing.read (s : N.Routing A) (h : N.Phylo) (d : Y ⊆ N.leaves) (n : Y.Nonempty) :
    N.readout A Y = N.prune A Y := by
  rw [readout_eq s.1 d]
  obtain ⟨q,_⟩ := traced_core h.toClean s.1 (fun v m i => (s.2 v m i).exists) d n
  obtain ⟨m,t⟩ := contract_normal q.reach (card_le_card q.below.nodes)
  exact (suppress_eq q.reach (card_le_card q.below.nodes) m t).symm

lemma hierarchy_submask (s : Y ⊆ Z) (N : Network) (A : Finset Arc) :
    N.hierarchy A Y = (N.hierarchy A Z |>.image fun R => R ∩ Y).erase ∅ := by
  have incl (x : ℕ) :
      (Y.filter (ReflTransGen (arcRel A) x)) =
        (Z.filter (ReflTransGen (arcRel A) x)) ∩ Y := by
    ext v
    simp only [mem_filter,mem_inter]
    exact ⟨fun t => ⟨⟨s t.1,t.2⟩,t.1⟩,fun t => ⟨t.2,t.1.2⟩⟩
  ext K
  simp only [hierarchy,mem_erase,mem_image]
  refine and_congr_right fun ne => ?_
  constructor
  · rintro ⟨x,m,rfl⟩
    have k : (Z.filter (ReflTransGen (arcRel A) x)) ≠ ∅ := by
      intro z
      rw [incl,z,empty_inter] at ne
      contradiction
    exact ⟨_,⟨k,x,m,rfl⟩,(incl x).symm⟩
  rintro ⟨_,⟨_,x,m,rfl⟩,rfl⟩
  exact ⟨_,m,incl _⟩

lemma Displays.extend (h : N.Binary) (d : N.Displays T) :
    ∃ A ∈ N.routings, (N.readout A N.leaves).Restricts T := by
  obtain ⟨U,t,r,u⟩ := d.representative h
  obtain ⟨_,_,_,A,s,e⟩ := t.shows h.phylo
  obtain ⟨q,l,z⟩ := s.tree h.phylo Subset.rfl h.clean.leaves
  refine ⟨_,(routing_iff h.phylo).mpr s,?_⟩
  rw [s.read h.phylo Subset.rfl h.clean.leaves]
  refine ⟨q.tree h,d.1,by rw [l];exact d.2.1,?_⟩
  rw [← r.equal]
  have k : N.hierarchy A T.leaves = U.deck T.leaves := by
    rw [←u];exact e
  rw [←k,hierarchy_submask d.2.1 N A,←z,deck,hierarchy_submask d.2.1 _ _]
  rfl

lemma Routing.as_mask (s : N.Routing A) (h : N.Phylo) (d : Y ⊆ N.leaves) (n : Y.Nonempty) :
    Current (N.readout A N.leaves) Y (N.readout A Y) ∧ (N.readout A N.leaves).leaves = N.leaves := by
  rw [s.read h d n,s.read h Subset.rfl h.toClean.leaves]
  obtain ⟨u,m,q⟩ := s.tree h d n
  obtain ⟨_,a,r⟩ := s.tree h Subset.rfl h.toClean.leaves
  refine ⟨⟨h.display u.display,u.single,m,by rwa [a],?_⟩,a⟩
  rw [q,hierarchy_submask d N A,←r,deck,deck,hierarchy_submask d _ _]

end
end Network
end LevelOneCover
