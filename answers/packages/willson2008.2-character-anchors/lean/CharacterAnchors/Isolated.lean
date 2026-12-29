module

public import CharacterAnchors.Crossings

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

variable {n : ℕ} {N : Network n} {x p q a b u v : Fin n} {i j : ℕ}

lemma reversed (iso : Isolated N x p q) : Isolated N x q p :=
  fun _ _ c => (iso _ _ c).symm

lemma locate_parent (h : SimpleHomoplasy N) (pos : PositiveNormals N)
    (iso : Isolated N x p q) (none : privateSites N p = ∅)
    (ua : Arc N u a) (va : Arc N v a) (ne : u ≠ v)
    (o : i ∈ N.origin u) (z : j ∈ N.origin v)
    (pi : support N i = {x,p}) (qj : support N j = {x,q})
    (ax : NormalPath N a x) : u = p := by
  obtain ⟨b,hb,ub⟩ := h.1.2.2.2.2 u
  have jb := missing_parent_site h va ua ne.symm z ub
  have bm := mem_support.mpr ⟨hb, passed h ub (h.2.1 _ o)⟩
  rw [pi,mem_insert,mem_singleton] at bm
  have eq := bm.resolve_left (fun e => jb (e.symm ▸ (pair_mem qj).1.2))
  subst b
  by_contra up
  have pr : p ≠ N.root := by
    intro eq
    exact up (antisymmetric h.1 (normal_path_anc ub) (by rw [eq];exact (h.1.1 u).1))
  obtain ⟨t,ot⟩ := pos p pr (normal_last ub up)
  have px := origin_ancestor h ot ((isolated_parent_subset iso pi none) (h.2.1 _ ot))
  rcases normal_cut ax px with pa | ⟨ap,_⟩
  · refine h.1.2.1 _ _ ua ⟨p,Ne.symm up,?_,normal_path_anc ub,pa⟩
    intro eq
    exact jb (eq.symm ▸ immediate h z va)
  exact jb (passed h ap (immediate h z va))

lemma bind_parents (h : SimpleHomoplasy N) (pos : PositiveNormals N)
    (iso : Isolated N x p q) (nx : privateSites N x = ∅)
    (np : privateSites N p = ∅) (nq : privateSites N q = ∅)
    (pq : p ≠ q) (ua : Arc N u a) (va : Arc N v a) (ne : u ≠ v)
    (o : i ∈ N.origin u) (z : j ∈ N.origin v)
    (pi : support N i = {x,p}) (qj : support N j = {x,q}) :
    a = x ∧ u = p ∧ v = q := by
  obtain ⟨b,hb,ab⟩ := h.1.2.2.2.2 a
  have bx := unique_double pi qj pq hb (passed h ab (immediate h o ua))
    (passed h ab (immediate h z va))
  subst b
  have up := locate_parent h pos iso np ua va ne o z pi qj ab
  have vq := locate_parent h pos (reversed iso) nq va ua ne.symm z o qj pi ab
  refine ⟨?_,up,vq⟩
  subst p q
  by_contra ax
  have xr : x ≠ N.root := by
    intro eq
    exact ax (antisymmetric h.1 (normal_path_anc ab) (by rw [eq];exact (h.1.1 a).1))
  obtain ⟨t,ot⟩ := pos _ xr (normal_last ab ax)
  rcases mem_union.mp (isolated_child_cover iso pi nx (h.2.1 _ ot)) with left|right
  · exact backward h.1 ua ((normal_path_anc ab).trans (origin_ancestor h ot left))
  exact backward h.1 va ((normal_path_anc ab).trans (origin_ancestor h ot right))

theorem isolatedRecognition {n : ℕ} {N : Network n} {x p q : Fin n}
    (h : SimpleHomoplasy N) (hk : AtMostTwo N) (pos : PositiveNormals N)
    (iso : Isolated N x p q) (cross : ∃ i j, Cross (support N i) (support N j))
    (emptyX : privateSites N x = ∅) (emptyP : privateSites N p = ∅)
    (emptyQ : privateSites N q = ∅) (pq : p ≠ q) :
    Hybrid N x ∧ Parents N x = {p,q} ∧ Children N p = {x} ∧ Children N q = {x} := by
  obtain ⟨w,hw⟩ := (crossingCharacterization h pos).mpr cross
  obtain ⟨a,ha,normal⟩ := earliest h.1 hw
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp ha
  have ua := parent_iff.mp hu
  have va := parent_iff.mp hv
  obtain ⟨i,o⟩ := pos _ (nonroot_parent h.1 ua ha) (normal u ua)
  obtain ⟨j,z⟩ := pos _ (nonroot_parent h.1 va ha) (normal v va)
  have c := parent_site_cross h ua va ne o z
  rcases iso i j c with ⟨pi,qj⟩|⟨qi,pj⟩
  · obtain ⟨rfl,rfl,rfl⟩ := bind_parents h pos iso emptyX emptyP emptyQ pq ua va ne o z pi qj
    exact ⟨ha,(pair_parents hk ne ua va).2,
      (forced_child_set h ha (edge_ne h.1 ua).symm pi o).1,
      (forced_child_set h ha (edge_ne h.1 va).symm qj z).1⟩
  obtain ⟨rfl,rfl,rfl⟩ := bind_parents h pos iso emptyX emptyP emptyQ pq va ua ne.symm z o pj qi
  exact ⟨ha,(pair_parents hk ne.symm va ua).2,
    (forced_child_set h ha (edge_ne h.1 va).symm pj z).1,
    (forced_child_set h ha (edge_ne h.1 ua).symm qi o).1⟩

end CharacterAnchors
