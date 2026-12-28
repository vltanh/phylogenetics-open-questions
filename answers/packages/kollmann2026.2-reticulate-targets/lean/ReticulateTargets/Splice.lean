module

public import ReticulateTargets.Graph

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M P : Network} {u v w x y z : ℕ}

lemma Can.edge (h : N.Can x y) : N.E x y := (children_unique.mp h.out y).mpr rfl

lemma Can.only (h : N.Can x y) (e : N.E x z) : z = y := (children_unique.mp h.out z).mp e

lemma splice_edge :
    (N.splice x y).E u v ↔ u ≠ x ∧ ∃ w, N.E u w ∧ remap x y w = v := by
  simp only [E, arcRel, splice, mem_image, mem_filter, Prod.exists, Prod.mk.injEq]
  grind

lemma splice_edge' (hne : x ≠ y) :
    (N.splice x y).E u v ↔ u ≠ x ∧ v ≠ x ∧ (N.E u v ∨ N.E u x ∧ v = y) := by
  rw [splice_edge]
  simp only [remap]
  constructor
  · rintro ⟨hx,w,hw,rfl⟩
    split <;> grind
  rintro ⟨hx,hv,e|⟨e,rfl⟩⟩
  · exact ⟨hx,v,e,by simp [hv]⟩
  exact ⟨hx,x,e,by simp⟩

lemma splice_children (hne : u ≠ x) :
    (N.splice x y).children u = (N.children u).image (remap x y) := by
  ext
  simp [splice_edge, hne]

lemma splice_parents (hne : x ≠ y) (h : N.Can x y) (hv : v ≠ x) :
    (N.splice x y).parents v =
    if v = y then ((N.parents v).erase x ∪ N.parents x).erase x else N.parents v := by
  ext w
  have : N.E x v → v = y := h.only
  simp only [mem_parents, splice_edge' hne]
  split <;> simp only [mem_erase, mem_union, mem_parents] <;> grind

lemma Can.before (h : N.Can x y) (e : (N.splice x y).E u v) : N.Before u v := by
  obtain ⟨_,w,hw,rfl⟩ := splice_edge.mp e
  unfold remap
  split
  · subst w; exact hw.path.tail h.edge
  exact hw.path

lemma Can.path (h : N.Can x y) (e : (N.splice x y).Before u v) : N.Before u v := by
  induction e with
  | single e => exact h.before e
  | tail _ e ih => exact ih.trans (h.before e)

lemma Can.clean (h : N.Can x y) (hc : N.Clean) (conn : ∀ v ∈ N.nodes, N.Reaches N.root v) : (N.splice x y).Clean := by
  refine ⟨?_,fun v hv => hc.acyc _ (h.path hv)⟩
  intro v hv
  obtain ⟨hn,w,hw,he⟩ := splice_edge.mp hv
  have hx := hc.root v
  have himp : x = N.root → ∀ a, N.E a y → a = x := by
    intro hroot a he
    rcases (conn a he.left).cases_head with e|⟨u,hu,ha⟩
    · exact e.symm.trans hroot.symm
    have hu' := h.only (hroot.symm ▸ hu)
    subst u
    exact (hc.acyc _ (TransGen.trans_right ha he.path)).elim
  change remap x y w = remap x y N.root at he
  by_cases hwx : w = x
  · subst w
    by_cases hroot : x = N.root
    · exact hx (hroot ▸ hw)
    have hy : y = N.root := by simpa [remap,Ne.symm hroot] using he
    exact hc.root _ (hy ▸ h.edge)
  by_cases hroot : x = N.root
  · have hy : w = y := by simpa [remap,hwx,hroot.symm] using he
    exact hn (himp hroot v (hy ▸ hw))
  have hw' : w = N.root := by simpa [remap,hwx,Ne.symm hroot] using he
  exact hx (hw' ▸ hw)

lemma Can.nodes_sub (h : N.Can x y) (hc : N.Clean) :
    (N.splice x y).nodes ⊆ N.nodes.erase x := by
  intro v hv
  rw [mem_erase]
  have hn := hc.ne h.edge
  rcases mem_nodes.mp hv with hr|⟨w,hw⟩|⟨u,hu⟩
  · subst v
    change remap x y N.root ≠ x ∧ remap x y N.root ∈ N.nodes
    unfold remap; split
    · exact ⟨hn.symm,h.edge.right⟩
    exact ⟨by assumption, root_mem _⟩
  · obtain ⟨hne,_,ee⟩ := (splice_edge' hn).mp hw
    exact ⟨hne,ee.elim (fun e => e.left) (fun e => e.1.left)⟩
  obtain ⟨_,hne,ee⟩ := (splice_edge' hn).mp hu
  exact ⟨hne,ee.elim (fun e => e.right) (fun e => e.2.symm ▸ h.edge.right)⟩

lemma Binary.rooted (h : N.Binary) : N.Rooted := ⟨h.clean,fun _ hv => h.reachable hv⟩

lemma Can.reaches (h : N.Can x y) (e : N.Reaches v w) :
    (N.splice x y).Reaches (remap x y v) (remap x y w) := by
  induction e with
  | refl => exact .refl
  | @tail a b _ ha ih =>
    by_cases e : a = x
    · subst a; have he := h.only ha; subst b
      simpa [remap] using ih
    exact ih.tail (splice_edge.mpr ⟨by simp [remap,e],b,by simp [remap,e,ha],rfl⟩)

lemma Can.rooted (h : N.Can x y) (hc : N.Rooted) : (N.splice x y).Rooted := by
  refine ⟨h.clean hc.toClean hc.conn,?_⟩
  intro v hv
  obtain ⟨ne,hn⟩ := mem_erase.mp (h.nodes_sub hc.toClean hv)
  have hp := h.reaches (hc.conn _ hn)
  rwa [show remap x y v = v by simp [remap,ne]] at hp

lemma Can.nodes_eq (h : N.Can x y) (hc : N.Rooted) :
    (N.splice x y).nodes = N.nodes.erase x := by
  refine Subset.antisymm (h.nodes_sub hc.toClean) ?_
  intro v hv
  obtain ⟨hne,hen⟩ := mem_erase.mp hv
  have hp := h.reaches (hc.conn v hen)
  rw [show remap x y v = v by simp [remap,hne]] at hp
  cases hp with
  | refl => exact root_mem _
  | tail _ e => exact e.right

lemma Can.nodes_lt (h : N.Can x y) (hc : N.Rooted) :
    (N.splice x y).nodes.card < N.nodes.card := by
  rw [h.nodes_eq hc]
  exact card_erase_lt_of_mem h.edge.left

lemma Can.commute (h : N.Can x y) (k : N.Can u v) (hc : N.Clean) (ne : x ≠ u) :
    (N.splice x y).splice u (remap x y v) = (N.splice u v).splice x (remap u v y) := by
  have hy := hc.ne h.edge
  have hv := hc.ne k.edge
  have hf : ¬(y = u ∧ v = x) := by
    rintro ⟨rfl,rfl⟩
    exact hc.rev h.edge k.edge
  have comm (z : ℕ) :
      remap u (remap x y v) (remap x y z) = remap x (remap u v y) (remap u v z) := by
    unfold remap
    split_ifs <;> grind
  apply edge_ext (comm _)
  intro a b
  simp only [splice_edge]
  constructor
  · rintro ⟨nu,_,⟨nx,z,e,rfl⟩,rfl⟩
    exact ⟨nx,_,⟨nu,z,e,rfl⟩,(comm z).symm⟩
  rintro ⟨nx,_,⟨nu,z,e,rfl⟩,rfl⟩
  exact ⟨nu,_,⟨nx,z,e,rfl⟩,comm z⟩

lemma Can.after (h : N.Can x y) (k : N.Can u v) (hc : N.Clean) (ne : u ≠ x) :
    (N.splice x y).Can u (remap x y v) := by
  constructor
  · rw [splice_children ne, k.out, image_singleton]
  rcases k.incoming with e|e
  · left
    exact (show (N.splice x y).root = u from by simp [splice,remap,← e,ne]).symm
  by_cases he : u = y
  · subst u
    have hy := parent_of_one e h.edge
    rcases h.incoming with eq|h₁
    · left; simp [splice,remap,← eq]
    right
    have hv : x ∉ N.parents x := fun a => hc.acyc _ (mem_parents.mp a).path
    rw [inDegree, splice_parents (hc.ne h.edge) h ne, ite_eq_left rfl, hy,
        erase_singleton, empty_union, erase_eq_of_notMem hv]
    exact h₁
  right
  rw [inDegree, splice_parents (hc.ne h.edge) h ne, ite_eq_right he]
  exact e

lemma Can.step (h : N.Can x y) (hc : N.Rooted) : N.Step (N.splice x y) :=
  ⟨hc,_,_,h,rfl⟩

lemma Step.target (h : N.Step M) : M.Rooted := by
  obtain ⟨hc,x,y,k,rfl⟩ := h
  exact k.rooted hc

lemma Step.lt (h : N.Step M) : M.nodes.card < N.nodes.card := by
  obtain ⟨hc,x,y,k,rfl⟩ := h
  exact k.nodes_lt hc

lemma Step.diamond (N M P : Network) (a : Step N M) (b : Step N P) :
    ∃ Q, ReflGen Step M Q ∧ Moves P Q := by
  obtain ⟨hc,x,y,h,rfl⟩ := a
  obtain ⟨_,u,v,k,rfl⟩ := b
  by_cases he : x = u
  · subst u
    have := h.only k.edge
    subst v
    exact ⟨_,.refl,.refl⟩
  refine ⟨_,.single ((h.after k hc.toClean (Ne.symm he)).step (h.rooted hc)),?_⟩
  rw [h.commute k hc.toClean he]
  exact .single ((k.after h hc.toClean he).step (k.rooted hc))

lemma Moves.join (a : Moves N M) (b : Moves N P) :
    ∃ Q, Moves M Q ∧ Moves P Q := church_rosser Step.diamond a b

end
end Network
end ReticulateTargets
