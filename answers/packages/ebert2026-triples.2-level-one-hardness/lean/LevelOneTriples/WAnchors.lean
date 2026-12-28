module

public import LevelOneTriples.WTriples

@[expose] public noncomputable section

namespace LevelOneTriples.Witness.Frame
open Finset N

variable (F : Frame)

variable {F} (hs : F.Sound)
include hs

lemma required (hn : F.net = true) {i j : ℕ}
    (hi : i ≤ F.last false) (hj : j ≤ F.last true)
    (ex : F.name false i = .a) (ey : F.name true j = .b) :
    ∀ t ∈ anchorRequired, Displays F.graph t := by
  have lsa : Lca F.graph (.leaf .sentinel) (.leaf .a) (F.code bridge) := by
    rw [← ex]
    refine lca hs (u := sent) (v := tip false i) hn hi hn
      (by simp [above]) (by simp [above,side]) ?_
    intro z _
    cases z <;> simp [above,side,below]
  have lsb : Lca F.graph (.leaf .sentinel) (.leaf .b) (F.code root) := by
    rw [← ey]
    refine lca hs (u := sent) (v := tip true j) hn hj trivial trivial trivial ?_
    intro z _
    cases z <;> simp [above,side,below]
  have lab : Lca F.graph (.leaf .a) (.leaf .b) (F.code root) := by
    rw [← ex,← ey]
    refine lca hs (u := tip false i) (v := tip true j) hi hj trivial trivial trivial ?_
    intro z _
    cases z <;> simp [above,side,below] <;> grind
  have lad : Lca F.graph (.leaf .a) (.leaf .bottom) (F.code (fork false)) := by
    rw [← ex]
    refine lca hs (u := tip false i) (v := bot) hi hn hn
      (by simp [above,side]) (by simp [above]) ?_
    intro z _
    cases z <;> simp [above,side,below]
  have lds : Lca F.graph (.leaf .bottom) (.leaf .sentinel) (F.code bridge) := by
    refine lca hs (u := bot) (v := sent) hn hn hn
      (by simp [above]) (by simp [above]) ?_
    intro z _
    cases z <;> simp [above,side,below]
  intro t ht
  simp only [anchorRequired,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact ⟨by decide,by decide,by decide,_,_,lsa,lsb,lab,by simp [code],
      F.from_root (v := bridge) hn⟩
  · exact ⟨by decide,by decide,by decide,_,_,lad,
      ⟨lsa.1,lsa.2.2.1,lsa.2.1,fun t ht h g => lsa.2.2.2 t ht g h⟩,lds,
      by simp [code],F.reach_up (u := bridge) (v := fork false) hn (by simp [out])⟩

lemma dummy_left {O : Finset Taxon} {c : Taxon → Bool} {x y : Taxon} {i : ℕ}
    (hi : i < F.extra) (hx : x ∈ F.labels O) (hy : y ∈ F.labels O)
    (h : Arranged F.toOrderData O c) :
    ¬ Displays F.graph ⟨.dummy i,x,y⟩ := by
  intro d
  obtain ⟨X,hX,ex⟩ := F.unpack ((F.label_iff h x).mpr hx)
  obtain ⟨Y,hY,ey⟩ := F.unpack ((F.label_iff h y).mpr hy)
  obtain ⟨w,_,hu,hv,hz⟩ := (witness hs (X := pad i) hi hX hY rfl ex ey d).1
  cases w <;> simp [above,side,below] at hu hv hz
  subst X
  subst i
  exact d.1 (Vertex.leaf.inj ex)

lemma dummy_right {O : Finset Taxon} {c : Taxon → Bool} {x y : Taxon} {i : ℕ}
    (hi : i < F.extra) (hx : x ∈ F.labels O) (hy : y ∈ F.labels O)
    (h : Arranged F.toOrderData O c) :
    ¬ Displays F.graph ⟨x,.dummy i,y⟩ := by
  rintro ⟨h₁,h₂,h₃,u,v,hu,hv,hw,hd⟩
  exact dummy_left hs hi hx hy h
    ⟨Ne.symm h₁,h₃,h₂,u,v,⟨hu.1,hu.2.2.1,hu.2.1,fun t ht h g => hu.2.2.2 t ht g h⟩,hw,hv,hd⟩

omit hs in
lemma anchor_indices {O : Finset Taxon} {c : Taxon → Bool} (h : Auxiliary O c)
    (a : Arranged F.toOrderData O c) :
    (∃ i, i ≤ F.last false ∧ F.name false i = .a) ∧
    (∃ j, j ≤ F.last true ∧ F.name true j = .b) := by
  have ha := locate a (x := .a) (by simp)
  have hb := locate a (x := .b) (by simp)
  rw [h.1] at ha
  rw [h.2.1] at hb
  exact ⟨ha,hb⟩

omit hs in
lemma reverse_pair {G : Network} {x y z : Taxon} :
    Displays G ⟨x,y,z⟩ → Displays G ⟨y,x,z⟩ := by
  rintro ⟨h₁,h₂,h₃,u,v,hu,hv,hw,hd⟩
  exact ⟨Ne.symm h₁,h₃,h₂,u,v,⟨hu.1,hu.2.2.1,hu.2.1,fun t ht h g => hu.2.2.2 t ht g h⟩,hw,hv,hd⟩

omit hs in
lemma tree_exclusions {O : Finset Taxon} {c : Taxon → Bool} (h : Auxiliary O c)
    (a : Arranged F.toOrderData O c) (hn : F.net = false)
    (degree : ℕ) (he : F.extra = degree-2) :
    (∀ x ∈ treeAnchors degree, ∀ y ∈ treeAnchors degree,
        ∀ z ∈ treeAnchors degree ∪ O, ¬ Displays F.graph ⟨x,y,z⟩) ∧
    (∀ i < degree - 2, ∀ x ∈ O, ¬ Displays F.graph ⟨.dummy i,x,.a⟩) := by
  have hs : F.Sound := ⟨O,c,a⟩
  obtain ⟨⟨i,hi,ex⟩,⟨j,hj,ey⟩⟩ := anchor_indices h a
  have eq : F.labels O = treeAnchors degree ∪ O := by
    simp [labels,hn,treeAnchors,he,union_comm O]
  constructor
  · intro x hx y hy z hz d
    rw [← eq] at hz
    have hx' : x ∈ F.labels O := eq.symm ▸ mem_union_left _ hx
    have hy' : y ∈ F.labels O := eq.symm ▸ mem_union_left _ hy
    obtain ⟨Z,hZ,ez⟩ := F.unpack ((F.label_iff a z).mpr hz)
    have nd := opposite hs hi hj hZ ex ey ez
    simp only [treeAnchors,mem_union,mem_insert,mem_singleton,mem_image,mem_range] at hx hy
    rcases hx with (rfl|rfl)|⟨l,hl,rfl⟩ <;> rcases hy with (rfl|rfl)|⟨k,hk,rfl⟩
    all_goals first
      | exact d.1 rfl
      | exact nd d
      | exact nd (reverse_pair d)
      | exact dummy_left hs (by rwa [he]) hy' hz a d
      | exact dummy_right hs (by rwa [he]) hx' hz a d
  · intro l hl x hx
    apply dummy_left hs (i := l) (by rwa [he]) _ _ a
    · rw [eq]; exact mem_union_right _ hx
    · rw [eq]; simp [treeAnchors]

end LevelOneTriples.Witness.Frame
