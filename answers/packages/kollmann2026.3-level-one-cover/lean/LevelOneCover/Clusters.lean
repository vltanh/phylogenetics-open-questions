module

public import LevelOneCover.Targets

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

def cluster (N : Network) (Y : Finset ℕ) (u : ℕ) := Y.filter (N.Reaches u)
def deck (N : Network) (Y : Finset ℕ) := N.hierarchy N.arcs Y

lemma mem_cluster : z ∈ N.cluster Y x ↔ z ∈ Y ∧ N.Reaches x z := mem_filter

lemma starts (h : N.Reaches x y) (hy : y ∈ N.nodes) : x ∈ N.nodes := by
  rcases h.cases_head with e|⟨_,e,_⟩
  · exact e.symm ▸ hy
  exact e.left

lemma mem_deck (d : Y ⊆ N.nodes) :
    K ∈ N.deck Y ↔ K.Nonempty ∧ ∃ x, N.cluster Y x = K := by
  simp only [deck,hierarchy,mem_erase,mem_image,ne_empty_iff_nonempty]
  constructor
  · rintro ⟨k,x,_,e⟩
    exact ⟨k,x,e⟩
  rintro ⟨k,x,rfl⟩
  obtain ⟨a,ha⟩ := k
  obtain ⟨ha,hp⟩ := mem_cluster.mp ha
  exact ⟨⟨_,mem_cluster.mpr ⟨ha,hp⟩⟩,x,starts hp (d ha),rfl⟩

lemma leaf_nodes (N : Network) : N.leaves ⊆ N.nodes := fun _ h => (mem_leaf.mp h).1

lemma cluster_deck (d : Y ⊆ N.leaves) (p : N.Reaches x y) (m : y ∈ Y) :
    N.cluster Y x ∈ N.deck Y :=
  (mem_deck (d.trans N.leaf_nodes)).mpr ⟨⟨_,mem_cluster.mpr ⟨m,p⟩⟩,x,rfl⟩

lemma cluster_eq (d : Y ⊆ Z) :
    N.cluster Y x = N.cluster Z x ∩ Y := by
  ext y
  simp only [mem_cluster,mem_inter]
  exact ⟨fun h => ⟨⟨d h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

lemma deck_sub (dn : Y ⊆ N.nodes) (dm : Y ⊆ M.nodes) (s : Z ⊆ Y)
    (e : N.deck Y ⊆ M.deck Y) : N.deck Z ⊆ M.deck Z := by
  intro K h
  obtain ⟨k,x,rfl⟩ := (mem_deck (s.trans dn)).mp h
  have hz : (N.cluster Y x).Nonempty := k.mono (by rw [cluster_eq s];exact inter_subset_left)
  obtain ⟨_,y,eq⟩ := (mem_deck dm).mp (e ((mem_deck dn).mpr ⟨hz,x,rfl⟩))
  exact (mem_deck (s.trans dm)).mpr ⟨k,y,by rw [cluster_eq s,eq,← cluster_eq s]⟩

lemma deck_restrict (dn : Y ⊆ N.nodes) (dm : Y ⊆ M.nodes) (s : Z ⊆ Y)
    (e : N.deck Y = M.deck Y) : N.deck Z = M.deck Z :=
  Subset.antisymm (deck_sub dn dm s e.subset) (deck_sub dm dn s e.symm.subset)

lemma Can.cluster_eq (h : N.Can x y) (d : Y ⊆ N.leaves) (u : ℕ) :
    (N.splice x y).cluster Y (remap x y u) = N.cluster Y u := by
  ext z
  rw [mem_cluster,mem_cluster]
  refine and_congr_right fun hz => ?_
  have nz : z ≠ x := fun e => h.edge.not_leaf (e ▸ d hz)
  constructor
  · intro p
    have b : N.Reaches (remap x y u) z := by
      by_cases eq : remap x y u = z
      · rw [eq]
      exact (h.path (strict_of_ne p eq)).to_reflTransGen
    by_cases eq : u = x
    · subst u
      rw [remap_same] at b
      exact h.edge.desc.trans b
    rwa [remap_ne eq] at b
  intro p
  simpa only [remap_ne nz] using h.reaches p

lemma Can.deck_eq (h : N.Can x y) (c : N.Rooted) (d : Y ⊆ N.leaves) :
    (N.splice x y).deck Y = N.deck Y := by
  have dm : Y ⊆ (N.splice x y).nodes := by
    rw [h.nodes_eq c]
    exact fun z hz => mem_erase.mpr ⟨fun e => h.edge.not_leaf (e ▸ d hz),N.leaf_nodes (d hz)⟩
  ext K
  rw [mem_deck dm,mem_deck (d.trans N.leaf_nodes)]
  refine and_congr_right fun k => ?_
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨z,m⟩ := k
    obtain ⟨hz,p⟩ := mem_cluster.mp m
    have ne := (mem_erase.mp (h.nodes_sub c.toClean (starts p (dm hz)))).1
    exact ⟨u,by simpa only [remap_ne ne] using (h.cluster_eq d u).symm⟩
  rintro ⟨u,rfl⟩
  exact ⟨_,h.cluster_eq d u⟩

lemma Moves.deck_eq (h : N.Moves M) (d : Y ⊆ N.leaves) : M.deck Y = N.deck Y := by
  induction h with
  | refl => rfl
  | tail m e ih =>
    obtain ⟨c,x,y,g,rfl⟩ := e
    exact (g.deck_eq c (by rw [Moves.leaves m];exact d)).trans ih

lemma trace_deck (h : A ⊆ N.arcs) (d : Y ⊆ N.leaves) (e : (N.traced A Y).leaves = Y) :
    (N.traced A Y).deck Y = N.hierarchy A Y := by
  have dm : Y ⊆ (N.traced A Y).nodes := fun _ m => (N.traced A Y).leaf_nodes (e.symm ▸ m)
  have eq (u) : (N.traced A Y).cluster Y u =
      Y.filter (ReflTransGen (arcRel A) u) := by
    ext z
    rw [mem_cluster,mem_filter]
    refine and_congr_right fun hz => ?_
    constructor
    · exact ReflTransGen.mono (show (N.traced A Y).E ≤ arcRel A from
        fun _ _ f => (traced_edge.mp f).1) _ _
    intro p
    induction p using ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head f t ih => exact .head (traced_edge.mpr ⟨f,z,hz,t⟩) ih
  ext K
  rw [mem_deck dm]
  simp only [hierarchy,mem_erase,mem_image,ne_empty_iff_nonempty]
  refine and_congr_right fun k => ?_
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨z,m⟩ := k
    obtain ⟨hz,p⟩ := mem_cluster.mp m
    have q : N.Reaches u z := ReflTransGen.mono (show (N.traced A Y).E ≤ N.E from
      fun _ _ f => h (traced_edge.mp f).1) _ _ p
    exact ⟨u,starts q (N.leaf_nodes (d hz)),(eq u).symm⟩
  rintro ⟨u,_,rfl⟩
  exact ⟨u,eq u⟩

end
end Network
end LevelOneCover
