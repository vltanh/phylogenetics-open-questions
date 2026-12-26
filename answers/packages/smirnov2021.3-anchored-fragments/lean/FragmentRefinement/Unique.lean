module
public import FragmentRefinement.Defs

@[expose] public noncomputable section

namespace FragmentRefinement
open scoped Classical

variable {X : Type*} [DecidableEq X]
variable {C A B D : Finset X} {obs : Observations X} {tip : X → ℝ} {i j : X}

omit [DecidableEq X] in
private lemma follows_component {P : X → Prop}
    (preserve : ∀ {a b}, EdgeOn C obs a b → (P a ↔ P b))
    (hj : j ∈ C) (h : Component C obs i = Component C obs j) : P i ↔ P j := by
  have mem : j ∈ Component C obs j := by
    unfold Component
    exact Finset.mem_filter.mpr ⟨hj, .refl⟩
  rw [← h] at mem
  unfold Component at mem
  have path := (Finset.mem_filter.mp mem).2
  clear mem h hj
  induction path with
  | refl => exact Iff.rfl
  | tail _ e ih => exact ih.trans (preserve e)

omit [DecidableEq X] in
private lemma component_edge (hSym : SymmetricData obs) (e : EdgeOn C obs i j) :
    Component C obs i = Component C obs j := by
  have rev : EdgeOn C obs j i := by
    obtain ⟨hi,hj,d,w,hw⟩ := e
    exact ⟨hj,hi,d.symm,w,(hSym j i).trans hw⟩
  ext z
  simp only [Component, Finset.mem_filter]
  exact and_congr_right fun _ =>
    ⟨fun p => (Relation.ReflTransGen.single rev).trans p,
      fun p => (Relation.ReflTransGen.single e).trans p⟩

private lemma component_test (hSym : SymmetricData obs)
    (hd : D ∈ C.image (Component C obs)) (hi : i ∈ C) :
    i ∈ D ↔ Component C obs i = D := by
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hd
  constructor
  · intro m
    unfold Component at m
    have path := (Finset.mem_filter.mp m).2
    clear hi m
    induction path with
    | refl => rfl
    | tail _ e ih => exact (component_edge hSym e).symm.trans ih
  · intro eq
    rw [← eq]
    unfold Component
    exact Finset.mem_filter.mpr ⟨hi, .refl⟩

private lemma component_split (hSym : SymmetricData obs)
    (many : 1 < componentCount C obs) (hd : D ∈ C.image (Component C obs)) :
    IsPartitionSide C D ∧ EarlySplit C D obs := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hd
    unfold Component
    exact Finset.filter_subset _ _
  · obtain ⟨z, hz, eq⟩ := Finset.mem_image.mp hd
    exact ⟨z, (component_test hSym hd hz).mpr eq⟩
  · unfold componentCount at many
    obtain ⟨E, he, ne⟩ := Finset.exists_mem_ne many D
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hz, fun h => ne ((component_test hSym hd hz).mp h)⟩⟩
  · intro a ha b hb d w hw
    have e : EdgeOn C obs a b := ⟨ha,hb,d,w,hw⟩
    rw [component_test hSym hd ha, component_test hSym hd hb, component_edge hSym e]

omit [DecidableEq X] in
private lemma early_agree (early : EarlySplit C A obs) (hj : j ∈ C)
    (h : Component C obs i = Component C obs j) : i ∈ A ↔ j ∈ A := by
  apply follows_component (P := fun a => a ∈ A) _ hj h
  rintro a b ⟨ha,hb,d,v,hv⟩
  exact early a ha b hb d v hv

private lemma bound_not_early {w : ℝ} (early : EarlySplit C A obs)
    (bound : BoundColoring C B tip obs w) (eq : A = B ∨ A = C \ B) : False := by
  obtain ⟨a, ha, b, hb, d, hab⟩ := bound.1.1
  have same := early a ha b hb d w hab
  apply lt_irrefl w
  apply (bound.2.2 a ha b hb d w hab).mp
  rcases eq with rfl | rfl
  · exact same
  · simp [ha,hb] at same
    tauto

private lemma bound_agree {u w : ℝ} (left : BoundColoring C A tip obs u)
    (right : BoundColoring C B tip obs w) (hj : j ∈ C)
    (h : Component C obs i = Component C obs j) :
    (i ∈ A ↔ i ∈ B) ↔ (j ∈ A ↔ j ∈ B) := by
  have eq : u = w := by
    obtain ⟨a, ha, b, hb, d, hab⟩ := left.1.1
    obtain ⟨c, hc, f, hf, g, hcf⟩ := right.1.1
    exact le_antisymm (left.1.2 c hc f hf g w hcf) (right.1.2 a ha b hb d u hab)
  subst w
  apply follows_component (P := fun a => (a ∈ A ↔ a ∈ B)) _ hj h
  rintro a b ⟨ha,hb,d,v,hv⟩
  have ha' := left.2.2 a ha b hb d v hv
  have hb' := right.2.2 a ha b hb d v hv
  tauto

private lemma same_cut (left : IsPartitionSide C A) (right : IsPartitionSide C B)
    (x : X) (agree : ∀ z ∈ C, (z ∈ A ↔ z ∈ B) ↔ (x ∈ A ↔ x ∈ B)) :
    A = B ∨ A = C \ B := by
  by_cases hx : x ∈ A ↔ x ∈ B
  · left
    ext z
    by_cases hz : z ∈ C
    · exact (agree z hz).mpr hx
    · exact iff_of_false (fun h => hz (left.1 h)) (fun h => hz (right.1 h))
  · right
    ext z
    rw [Finset.mem_sdiff]
    by_cases hz : z ∈ C
    · have neg := mt (agree z hz).mp hx
      tauto
    · exact iff_of_false (fun h => hz (left.1 h)) (fun h => hz h.1)

private lemma connected_coloring (one : componentCount C obs = 1)
    (left : IsPartitionSide C A) (right : IsPartitionSide C B)
    (la : EarlySplit C A obs ∨ ∃ w, BoundColoring C A tip obs w)
    (lb : EarlySplit C B obs ∨ ∃ w, BoundColoring C B tip obs w) :
    A = B ∨ A = C \ B := by
  have conn : ∀ i ∈ C, ∀ j ∈ C, Component C obs i = Component C obs j :=
    fun _ hi _ hj => Finset.card_le_one.mp one.le _
      (Finset.mem_image_of_mem _ hi) _ (Finset.mem_image_of_mem _ hj)
  have exclude : ∀ D, IsPartitionSide C D → ¬ EarlySplit C D obs := by
    intro D hd early
    obtain ⟨x, hx⟩ := hd.2.1
    obtain ⟨y, hy⟩ := hd.2.2
    obtain ⟨hy, dy⟩ := Finset.mem_sdiff.mp hy
    exact dy ((early_agree early hy (conn x (hd.1 hx) y hy)).mp hx)
  obtain ⟨u, hu⟩ := la.resolve_left (exclude A left)
  obtain ⟨w, hw⟩ := lb.resolve_left (exclude B right)
  obtain ⟨x, hx⟩ := left.2.1
  exact same_cut left right x fun z hz =>
    bound_agree hu hw (left.1 hx) (conn z hz x (left.1 hx))

private lemma two_early (two : componentCount C obs = 2)
    (left : IsPartitionSide C A) (right : IsPartitionSide C B)
    (la : EarlySplit C A obs) (lb : EarlySplit C B obs) :
    A = B ∨ A = C \ B := by
  obtain ⟨x, ax⟩ := left.2.1
  have hx := left.1 ax
  obtain ⟨y, hy⟩ := left.2.2
  obtain ⟨hy, ay⟩ := Finset.mem_sdiff.mp hy
  have ne : Component C obs x ≠ Component C obs y :=
    fun h => ay ((early_agree la hy h).mp ax)
  have pcs : C.image (Component C obs) = {Component C obs x, Component C obs y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset (Finset.mem_image_of_mem _ hx)
        (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hy))
    · rw [Finset.card_pair ne]
      exact two.le
  have cases : ∀ z ∈ C, Component C obs z = Component C obs x ∨
      Component C obs z = Component C obs y := by
    intro z hz
    have m := Finset.mem_image_of_mem (Component C obs) hz
    simpa [pcs] using m
  have opposite : ¬(x ∈ B ↔ y ∈ B) := by
    intro eq
    have flat : ∀ z ∈ C, z ∈ B ↔ y ∈ B := by
      intro z hz
      rcases cases z hz with h | h
      · exact (early_agree lb hx h).trans eq
      · exact early_agree lb hy h
    obtain ⟨z, bz⟩ := right.2.1
    obtain ⟨t, ht⟩ := right.2.2
    obtain ⟨ht, bt⟩ := Finset.mem_sdiff.mp ht
    exact bt ((flat t ht).mpr ((flat z (right.1 bz)).mp bz))
  apply same_cut left right x
  intro z hz
  rcases cases z hz with h | h
  · rw [early_agree la hx h, early_agree lb hx h]
  · rw [early_agree la hy h, early_agree lb hy h]
    tauto

theorem unique_root_split_of (C : Finset X) (lower : ℝ) (tip : X → ℝ)
    (obs : Observations X) (hTwo : 2 ≤ C.card) (hSym : SymmetricData obs)
    (hReal : ∃ tree, Realizes C lower tip obs tree)
    (crit : ∀ A, RootSplit C A lower tip obs ↔ IsPartitionSide C A ∧
      (EarlySplit C A obs ∨ ∃ w, BoundColoring C A tip obs w))
    (existsColor : ∀ w, KnownMin C obs w → (∀ i ∈ C, w < tip i) →
      ∃ A, IsPartitionSide C A ∧ BoundColoring C A tip obs w) :
    UniqueSplit C lower tip obs ↔
      componentCount C obs = 1 ∨
        (componentCount C obs = 2 ∧
          ¬ ∃ w, KnownMin C obs w ∧ ∀ i ∈ C, w < tip i) := by
  obtain ⟨_, _⟩ := hReal
  constructor
  · intro unique
    by_cases one : componentCount C obs = 1
    · exact .inl one
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have hx' := Finset.mem_image_of_mem (Component C obs) hx
    have pos : 0 < componentCount C obs := Finset.card_pos.mpr ⟨_, hx'⟩
    have many : 1 < componentCount C obs := by omega
    have root : ∀ D ∈ C.image (Component C obs), RootSplit C D lower tip obs := by
      intro D hd
      obtain ⟨side, early⟩ := component_split hSym many hd
      exact (crit D).mpr ⟨side, .inl early⟩
    have sub : C.image (Component C obs) ⊆
        {Component C obs x, C \ Component C obs x} := by
      intro D hd
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        unique D _ (root D hd) (root _ hx')
    have le : componentCount C obs ≤ 2 :=
      (Finset.card_le_card sub).trans Finset.card_le_two
    refine .inr ⟨le.antisymm many, ?_⟩
    rintro ⟨w, hw, below⟩
    obtain ⟨D, side, bound⟩ := existsColor w hw below
    exact bound_not_early (component_split hSym many hx').2 bound
      (unique _ D (root _ hx') ((crit D).mpr ⟨side, .inr ⟨w, bound⟩⟩))
  · intro count A B hA hB
    obtain ⟨left, la⟩ := (crit A).mp hA
    obtain ⟨right, lb⟩ := (crit B).mp hB
    rcases count with one | ⟨two, noMin⟩
    · exact connected_coloring one left right la lb
    · have exclude : ∀ D, ¬ ∃ w, BoundColoring C D tip obs w := by
        rintro D ⟨w, h⟩
        exact noMin ⟨w,h.1,h.2.1⟩
      exact two_early two left right (la.resolve_right (exclude A)) (lb.resolve_right (exclude B))

end FragmentRefinement
