module

public import EQSCherry.Cherries

@[expose] public section

namespace EQSCherry
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private theorem subdivision_crossing {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) {A C D F : Finset α}
    (aS : A ∈ S) (cS : C ∈ S) (dS : D ∈ S) (fS : F ∈ S)
    (un : C ∪ D = A) (disj : Disjoint C D) (fA : F ⊆ A)
    {c d : α} (cc : c ∈ C) (cf : c ∈ F) (dd : d ∈ D) (df : d ∈ F) : F = A := by
  have cA : C ⊆ A := un ▸ subset_union_left
  have dA : D ⊆ A := un ▸ subset_union_right
  have cfsub : C ⊆ F := by
    rcases hS.compatible C cS F fS with h|h|h|h
    · exact (disjoint_left.mp h cc cf).elim
    · exact h
    · exact (disjoint_left.mp disj (h df) dd).elim
    · have all : U ⊆ A := h ▸ union_subset cA fA
      exact (hS.proper aS (Subset.antisymm (hS.bounded _ aS) all)).elim
  have dfsub : D ⊆ F := by
    rcases hS.compatible D dS F fS with h|h|h|h
    · exact (disjoint_left.mp h dd df).elim
    · exact h
    · exact (disjoint_left.mp disj cc (h cf)).elim
    · have all : U ⊆ A := h ▸ union_subset dA fA
      exact (hS.proper aS (Subset.antisymm (hS.bounded _ aS) all)).elim
  exact Subset.antisymm fA (un ▸ union_subset cfsub dfsub)

/-- Contracting any collection of disjoint pendant subtrees preserves the exact
binary split-system representation. No reconstruction conclusion is assumed. -/
theorem quotient_system {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (f : α → β) (fib : SideFibers U f S) :
    BinarySystem (U.image f) (quotientSides U f S) := by
  classical
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro B hB; exact (mem_quotientSides.mp hB).1
  · intro B hB
    have pS := (mem_quotientSides.mp hB).2
    obtain ⟨x,hx⟩ := hS.nonempty _ pS
    exact ⟨f x,(mem_pull.mp hx).2⟩
  · intro B hB
    obtain ⟨bound,pS⟩ := mem_quotientSides.mp hB
    refine mem_quotientSides.mpr ⟨sdiff_subset,?_⟩
    rw [pull_complement]; exact hS.complement _ pS
  · intro B hB C hC
    obtain ⟨boundB,bS⟩ := mem_quotientSides.mp hB
    obtain ⟨boundC,cS⟩ := mem_quotientSides.mp hC
    rcases hS.compatible _ bS _ cS with h|h|h|h
    · left
      apply disjoint_left.mpr
      intro y yB yC
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (boundB yB)
      exact disjoint_left.mp h (mem_pull.mpr ⟨hx,yB⟩) (mem_pull.mpr ⟨hx,yC⟩)
    · right;left
      intro y yB
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (boundB yB)
      exact (mem_pull.mp (h (mem_pull.mpr ⟨hx,yB⟩))).2
    · right;right;left
      intro y yC
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (boundC yC)
      exact (mem_pull.mp (h (mem_pull.mpr ⟨hx,yC⟩))).2
    · right;right;right
      apply pull_injective (union_subset boundB boundC) (subset_refl _)
      simpa using h
  · intro B hB b2
    obtain ⟨boundB,aS⟩ := mem_quotientSides.mp hB
    let A := pull U f B
    have a2 : 2 ≤ A.card := by
      have : B.card ≤ A.card := by
        rw [← image_pull boundB]
        exact card_image_le
      omega
    obtain ⟨C,cS,D,dS,disj,un⟩ := hS.binary A aS a2
    have cA : C ⊆ A := un ▸ subset_union_left
    have dA : D ⊆ A := un ▸ subset_union_right
    have noCross : ∀ c ∈ C, ∀ d ∈ D, f c ≠ f d := by
      intro c cc d dd eq
      have cu : c ∈ U := (mem_pull.mp (cA cc)).1
      have du : d ∈ U := (mem_pull.mp (dA dd)).1
      let F := pull U f {f c}
      have fS : F ∈ S := fib _ (mem_image_of_mem f cu)
      have fA : F ⊆ A := by
        intro z hz
        obtain ⟨zu,zf⟩ := mem_pull.mp hz
        have zc : f z = f c := mem_singleton.mp zf
        exact mem_pull.mpr ⟨zu,zc.symm ▸ (mem_pull.mp (cA cc)).2⟩
      have fEq : F=A := subdivision_crossing hS aS cS dS fS un disj fA cc
        (by simp [F,cu]) dd (by simp [F,du,eq])
      have img : A.image f = {f c} := by
        rw [← fEq]
        exact image_pull (singleton_subset_iff.mpr (mem_image_of_mem f cu))
      have eqB : B={f c} := (image_pull boundB).symm.trans img
      rw [eqB,card_singleton] at b2; omega
    have satC : pull U f (C.image f) = C := by
      ext x
      constructor
      · intro hx
        obtain ⟨xu,himg⟩ := mem_pull.mp hx
        obtain ⟨c,cc,eq⟩ := mem_image.mp himg
        have xa : x ∈ A := mem_pull.mpr ⟨xu,eq ▸ (mem_pull.mp (cA cc)).2⟩
        rw [← un] at xa
        rcases mem_union.mp xa with xc|xd
        · exact xc
        · exact (noCross c cc x xd eq).elim
      · intro xc
        exact mem_pull.mpr ⟨hS.bounded _ cS xc,mem_image_of_mem f xc⟩
    have satD : pull U f (D.image f) = D := by
      ext x
      constructor
      · intro hx
        obtain ⟨xu,himg⟩ := mem_pull.mp hx
        obtain ⟨d,dd,eq⟩ := mem_image.mp himg
        have xa : x ∈ A := mem_pull.mpr ⟨xu,eq ▸ (mem_pull.mp (dA dd)).2⟩
        rw [← un] at xa
        rcases mem_union.mp xa with xc|xd
        · exact (noCross x xc d dd eq.symm).elim
        · exact xd
      · intro xd
        exact mem_pull.mpr ⟨hS.bounded _ dS xd,mem_image_of_mem f xd⟩
    refine ⟨C.image f,mem_quotientSides.mpr ⟨image_subset_image (hS.bounded _ cS),satC.symm ▸ cS⟩,
      D.image f,mem_quotientSides.mpr ⟨image_subset_image (hS.bounded _ dS),satD.symm ▸ dS⟩,?_,?_⟩
    · apply disjoint_left.mpr
      intro y hc hd
      obtain ⟨c,cc,ec⟩ := mem_image.mp hc
      obtain ⟨d,dd,ed⟩ := mem_image.mp hd
      exact noCross c cc d dd (ec.trans ed.symm)
    · rw [← image_union,un]
      exact image_pull boundB
  · intro y hy
    exact mem_quotientSides.mpr ⟨singleton_subset_iff.mpr hy,fib y hy⟩

/-- If a displayed quartet survives a side-fiber quotient, its separating edge
cannot split any fiber; consequently the same quartet survives as displayed. -/
theorem quotient_displayed {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (f : α → β) (fib : SideFibers U f S)
    {q : Quartet α} (hq : Displayed U S q) (hd : (q.map f).Distinct) :
    Displayed (U.image f) (quotientSides U f S) (q.map f) := by
  obtain ⟨_,qin,A,aS,qa,qb,qc,qd⟩ := hq
  have sat : pull U f (A.image f) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨xu,himg⟩ := mem_pull.mp hx
      obtain ⟨z,za,zx⟩ := mem_image.mp himg
      by_contra nx
      let F := pull U f {f x}
      have fS : F ∈ S := fib _ (mem_image_of_mem f xu)
      have xF : x ∈ F := by simp [F,xu]
      have zF : z ∈ F := by simp [F,hS.bounded _ aS za,zx]
      rcases hS.compatible A aS F fS with dis|sub|sub|un
      · exact disjoint_left.mp dis za zF
      · have aF := sub qa
        have bF := sub qb
        have eq : f q.a=f q.b := by simpa [F] using
          (mem_singleton.mp (mem_pull.mp aF).2).trans (mem_singleton.mp (mem_pull.mp bF).2).symm
        exact hd.1 eq
      · exact nx (sub xF)
      · have cF : q.c ∈ F := (mem_union.mp (un.symm ▸ qin.2.2.1)).resolve_left qc
        have dF : q.d ∈ F := (mem_union.mp (un.symm ▸ qin.2.2.2)).resolve_left qd
        have eq : f q.c=f q.d :=
          (mem_singleton.mp (mem_pull.mp cF).2).trans (mem_singleton.mp (mem_pull.mp dF).2).symm
        exact hd.2.2.2.2.2 eq
    · intro ha
      exact mem_pull.mpr ⟨hS.bounded _ aS ha,mem_image_of_mem f ha⟩
  refine ⟨hd,⟨mem_image_of_mem f qin.1,mem_image_of_mem f qin.2.1,
    mem_image_of_mem f qin.2.2.1,mem_image_of_mem f qin.2.2.2⟩,
    A.image f,mem_quotientSides.mpr ⟨image_subset_image (hS.bounded _ aS),sat.symm ▸ aS⟩,
    mem_image_of_mem f qa,mem_image_of_mem f qb,?_,?_⟩
  · intro hc
    exact qc (sat ▸ mem_pull.mpr ⟨qin.2.2.1,hc⟩)
  · intro hd'
    exact qd (sat ▸ mem_pull.mpr ⟨qin.2.2.2,hd'⟩)

/-- Every reduced internal vertex is an original internal vertex, pulled back. -/
theorem lift_tripod {U : Finset α} {S : Finset (Finset α)}
    (f : α → β) {V : Finset (Finset β)}
    (hv : Tripod (U.image f) (quotientSides U f S) V) :
    Tripod U S (V.image (pull U f)) := by
  have bounded : ∀ B ∈ V, B ⊆ U.image f :=
    fun B hB => (mem_quotientSides.mp (hv.sides B hB)).1
  refine ⟨?_,?_,?_,?_⟩
  · intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    exact (mem_quotientSides.mp (hv.sides B hB)).2
  · rw [card_image_of_injOn (fun B hB C hC eq => pull_injective (bounded B hB) (bounded C hC) eq)]
    exact hv.three
  · intro A hA C hC ne
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hC
    have bd : B≠D := fun eq => ne (eq ▸ rfl)
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp (hv.disjoint B hB D hD bd) (mem_pull.mp hx).2 (mem_pull.mp hy).2
  · ext x
    constructor
    · intro hx
      obtain ⟨A,hA,xa⟩ := mem_biUnion.mp hx
      obtain ⟨B,_,rfl⟩ := mem_image.mp hA
      exact (mem_pull.mp xa).1
    · intro xu
      have fx : f x ∈ V.biUnion id := hv.cover.symm ▸ mem_image_of_mem f xu
      obtain ⟨B,hB,xb⟩ := mem_biUnion.mp fx
      exact mem_biUnion.mpr ⟨pull U f B,mem_image_of_mem _ hB,mem_pull.mpr ⟨xu,xb⟩⟩

private theorem lifted_vertices_distinct {U : Finset α} {S : Finset (Finset α)}
    (f : α → β) {V W : Finset (Finset β)}
    (hv : Tripod (U.image f) (quotientSides U f S) V)
    (hw : Tripod (U.image f) (quotientSides U f S) W) (ne : V≠W) :
    V.image (pull U f) ≠ W.image (pull U f) := by
  intro eq
  apply ne
  have one : ∀ B ∈ V, B ∈ W := by
    intro B hB
    have hp : pull U f B ∈ W.image (pull U f) := eq ▸ mem_image_of_mem _ hB
    obtain ⟨C,hC,hCB⟩ := mem_image.mp hp
    have BC : C=B := pull_injective
      (mem_quotientSides.mp (hw.sides C hC)).1
      (mem_quotientSides.mp (hv.sides B hB)).1 hCB
    exact BC ▸ hC
  have two : ∀ B ∈ W, B ∈ V := by
    intro B hB
    have hp : pull U f B ∈ V.image (pull U f) := eq.symm ▸ mem_image_of_mem _ hB
    obtain ⟨C,hC,hCB⟩ := mem_image.mp hp
    have BC : C=B := pull_injective
      (mem_quotientSides.mp (hv.sides C hC)).1
      (mem_quotientSides.mp (hw.sides B hB)).1 hCB
    exact BC ▸ hC
  exact Subset.antisymm one two

private theorem map_at {U : Finset α} (f : α → β)
    {V : Finset (Finset β)} {a b c d : α}
    (h : At (V.image (pull U f)) a b c d) : At V (f a) (f b) (f c) (f d) := by
  obtain ⟨A,hA,B,hB,C,hC,ab,ac,bc,ha,hb,hc,hd⟩ := h
  obtain ⟨A',hA',rfl⟩ := mem_image.mp hA
  obtain ⟨B',hB',rfl⟩ := mem_image.mp hB
  obtain ⟨C',hC',rfl⟩ := mem_image.mp hC
  exact ⟨A',hA',B',hB',C',hC',
    fun eq => ab (eq ▸ rfl),fun eq => ac (eq ▸ rfl),fun eq => bc (eq ▸ rfl),
    (mem_pull.mp ha).2,(mem_pull.mp hb).2,(mem_pull.mp hc).2,(mem_pull.mp hd).2⟩

/-- Path coverage is inherited by all pendant-subtree quotients, a stronger
statement than just the one-cherry step used by the decoder. -/
theorem quotient_pathCover {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (f : α → β) (fib : SideFibers U f S)
    {Q : List (Quartet α)} (hQ : PathCover U S Q) :
    PathCover (U.image f) (quotientSides U f S) (quotientRecords f Q) := by
  refine ⟨?_,?_⟩
  · intro r hr
    obtain ⟨hm,hd⟩ := List.mem_filter.mp hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact quotient_displayed hS f fib (hQ.displayed q hq) (of_decide_eq_true hd)
  · intro V hv W hw ne
    obtain ⟨q,hq,conn⟩ := hQ.paths _ (lift_tripod f hv) _ (lift_tripod f hw)
      (lifted_vertices_distinct f hv hw ne)
    have mapped : Connects V W (q.map f) := by
      rcases conn with h|h
      · exact Or.inl ⟨map_at f h.1,map_at f h.2⟩
      · exact Or.inr ⟨map_at f h.1,map_at f h.2⟩
    have hd : (q.map f).Distinct := by
      rcases mapped with h|h
      · exact witness_distinct hv hw h
      · exact witness_distinct hw hv h
    refine ⟨q.map f,?_,mapped⟩
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨q,hq,rfl⟩,decide_eq_true hd⟩

end EQSCherry
