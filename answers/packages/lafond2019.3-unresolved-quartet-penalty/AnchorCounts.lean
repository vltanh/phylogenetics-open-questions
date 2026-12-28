module
public import BinaryBallots

@[expose] public section
namespace QuartetPenalty.AnchorTree
open Finset
variable {X : Type*} [DecidableEq X]

/-- Four-sets indexed by how many labels come from each of two disjoint sets. -/
def groups (A U : Finset X) (j k : ℕ) : Family X :=
  ((A.powersetCard j) ×ˢ (U.powersetCard k)).image (fun e => e.1∪e.2)

private theorem recover {A U S T : Finset X} (d:Disjoint A U) (a:S⊆A) (u:T⊆U) :
    (S∪T)∩A=S ∧ (S∪T)∩U=T := by
  constructor
  · ext x
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨h,ha⟩ => h.elim id (fun t => (disjoint_left.mp d ha (u t)).elim),
      fun s => ⟨Or.inl s,a s⟩⟩
  · ext x
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨h,hu⟩ => h.elim (fun s => (disjoint_left.mp d (a s) hu).elim) id,
      fun t => ⟨Or.inr t,u t⟩⟩

theorem mem_groups {A U S : Finset X} {j k:ℕ} (d:Disjoint A U) :
    S∈groups A U j k ↔ S⊆A∪U ∧ (S∩A).card=j ∧ (S∩U).card=k := by
  constructor
  · intro h
    obtain ⟨⟨P,Q⟩,m,rfl⟩ := mem_image.mp h
    obtain ⟨p,q⟩ := mem_product.mp m
    obtain ⟨pA,pc⟩ := mem_powersetCard.mp p
    obtain ⟨qU,qc⟩ := mem_powersetCard.mp q
    obtain ⟨e,f⟩ := recover d pA qU
    exact ⟨union_subset_union pA qU,(congrArg card e).trans pc,(congrArg card f).trans qc⟩
  · rintro ⟨sub,a,b⟩
    refine mem_image.mpr ⟨(S∩A,S∩U),mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,a⟩,
      mem_powersetCard.mpr ⟨inter_subset_right,b⟩⟩,?_⟩
    change (S∩A)∪(S∩U)=S
    rw [←inter_union_distrib_left,inter_eq_left.mpr sub]

theorem group_count (A U : Finset X) (d:Disjoint A U) (j k:ℕ) :
    (groups A U j k).card=A.card.choose j * U.card.choose k := by
  unfold groups
  rw [card_image_of_injOn,card_product,card_powersetCard,card_powersetCard]
  rintro ⟨P,Q⟩ m ⟨R,T⟩ n eq
  obtain ⟨p,q⟩ := mem_product.mp m
  obtain ⟨r,t⟩ := mem_product.mp n
  have l := recover d (mem_powersetCard.mp p).1 (mem_powersetCard.mp q).1
  have h := recover d (mem_powersetCard.mp r).1 (mem_powersetCard.mp t).1
  change P∪Q=R∪T at eq
  rw [eq] at l
  exact Prod.ext (l.1.symm.trans h.1) (l.2.symm.trans h.2)

/-- These are precisely the quartets with at most one anchor, hence the only
potential errors outside the rank comparisons in a constructed candidate. -/
def residual (A U : Finset X) : Family X :=
  ((A∪U).powersetCard 4).filter (fun S => (S∩A).card≤1)

theorem residual_count (A U : Finset X) (d:Disjoint A U) :
    (residual A U).card=U.card.choose 4 + A.card*U.card.choose 3 := by
  have split (S:Finset X) (sub:S⊆A∪U) : S.card=(S∩A).card+(S∩U).card := by
    have dl : Disjoint (S∩A) (S∩U) := d.mono inter_subset_right inter_subset_right
    rw [←card_union_of_disjoint dl,←inter_union_distrib_left,inter_eq_left.mpr sub]
  have eq : residual A U=groups A U 0 4 ∪ groups A U 1 3 := by
    ext S
    simp only [residual,mem_filter,mem_powersetCard,mem_union,mem_groups d]
    constructor
    · rintro ⟨⟨sub,c⟩,a⟩
      have := split S sub
      by_cases zero : (S∩A).card=0
      · exact Or.inl ⟨sub,zero,by omega⟩
      · exact Or.inr ⟨sub,by omega,by omega⟩
    · rintro (⟨sub,x,y⟩|⟨sub,x,y⟩) <;> have := split S sub <;> exact ⟨⟨sub,by omega⟩,by omega⟩
  have dis : Disjoint (groups A U 0 4) (groups A U 1 3) := disjoint_left.mpr
    (fun _ a b => by have u := ((mem_groups d).mp a).2.1; have v := ((mem_groups d).mp b).2.1; omega)
  rw [eq,card_union_of_disjoint dis,group_count _ _ d,group_count _ _ d]
  simp

/-- A ballot's uncontrolled contribution is bounded by this exact count times
the maximum cost of a quartet. The two anchors can have different sizes. -/
theorem anchor_residual (E : Ends X) : (residual (E.left∪E.right) E.ordinary).card =
    E.ordinary.card.choose 4 + (E.left.card+E.right.card)*E.ordinary.card.choose 3 := by
  rw [residual_count _ _ (disjoint_union_left.mpr ⟨E.lo,E.ro⟩),card_union_of_disjoint E.lr]


abbrev Triple (X : Type*) := X × X × Finset X

def domain (E : Ends X) := E.left ×ˢ (E.right ×ˢ E.ordinary.powersetCard 2)
def four (e : Triple X) := insert e.1 (insert e.2.1 e.2.2)
def slice (E : Ends X) := (domain E).image four

private theorem read_four (E : Ends X) (e : Triple X) (he : e∈domain E) :
    four e ∩ E.left = {e.1} ∧ four e ∩ E.right = {e.2.1} ∧ four e ∩ E.ordinary = e.2.2 := by
  obtain ⟨w,h⟩ := mem_product.mp he
  obtain ⟨z,s⟩ := mem_product.mp h
  have sub := (mem_powersetCard.mp s).1
  have wZ := disjoint_left.mp E.lr w
  have wU := disjoint_left.mp E.lo w
  have zW := disjoint_left.mp E.lr.symm z
  have zU := disjoint_left.mp E.ro z
  have dW := disjoint_iff_inter_eq_empty.mp (E.lo.symm.mono_left sub)
  have dZ := disjoint_iff_inter_eq_empty.mp (E.ro.symm.mono_left sub)
  simp only [four,insert_inter_of_mem w,insert_inter_of_notMem zW,dW,
    insert_inter_of_notMem wZ,insert_inter_of_mem z,dZ,insert_inter_of_notMem wU,
    insert_inter_of_notMem zU,inter_eq_left.mpr sub]
  simp

theorem slice_inj (E : Ends X) : Set.InjOn (four (X:=X)) (↑(domain E):Set (Triple X)) := by
  intro x hx y hy eq
  obtain ⟨wx,zx,px⟩ := read_four E x hx
  obtain ⟨wy,zy,py⟩ := read_four E y hy
  rw [eq] at wx zx px
  exact Prod.ext (singleton_injective (wx.symm.trans wy))
    (Prod.ext (singleton_injective (zx.symm.trans zy)) (px.symm.trans py))

theorem slice_count (E : Ends X) :
    (slice E).card=E.left.card*(E.right.card*E.ordinary.card.choose 2) := by
  rw [slice,card_image_of_injOn (slice_inj E),domain,card_product,card_product,card_powersetCard]

/-- Every source quartet is either among the rank comparisons, among the
bounded residual, or among the resolutions protected by the common anchor subtrees. -/
theorem quartet_partition (E : Ends X) (S : Finset X)
    (full:S⊆(E.left∪E.right)∪E.ordinary) (four_leaves:S.card=4) :
    2≤(S∩E.left).card ∨ 2≤(S∩E.right).card ∨ S∈slice E ∨ S∈residual (E.left∪E.right) E.ordinary := by
  by_cases lw : 2≤(S∩E.left).card
  · exact Or.inl lw
  by_cases rz : 2≤(S∩E.right).card
  · exact Or.inr (Or.inl rz)
  have union : (S∩E.left)∪(S∩E.right)∪(S∩E.ordinary)=S := by
    rw [←inter_union_distrib_left,←inter_union_distrib_left,inter_eq_left.mpr full]
  have wz : Disjoint (S∩E.left) (S∩E.right) := E.lr.mono inter_subset_right inter_subset_right
  have wu : Disjoint (S∩E.left) (S∩E.ordinary) := E.lo.mono inter_subset_right inter_subset_right
  have zu : Disjoint (S∩E.right) (S∩E.ordinary) := E.ro.mono inter_subset_right inter_subset_right
  have count := congrArg card union
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨wu,zu⟩),card_union_of_disjoint wz,four_leaves] at count
  apply Or.inr; apply Or.inr
  by_cases low : (S∩E.left).card+(S∩E.right).card≤1
  · apply Or.inr
    apply mem_filter.mpr
    exact ⟨mem_powersetCard.mpr ⟨full,four_leaves⟩,by rwa [inter_union_distrib_left,card_union_of_disjoint wz]⟩
  · apply Or.inl
    obtain ⟨w,ew⟩ := card_eq_one.mp (show (S∩E.left).card=1 by omega)
    obtain ⟨z,ez⟩ := card_eq_one.mp (show (S∩E.right).card=1 by omega)
    have hw : w∈S∩E.left := ew ▸ mem_singleton_self _
    have hz : z∈S∩E.right := ez ▸ mem_singleton_self _
    refine mem_image.mpr ⟨(w,z,S∩E.ordinary),mem_product.mpr ⟨(mem_inter.mp hw).2,
      mem_product.mpr ⟨(mem_inter.mp hz).2,mem_powersetCard.mpr ⟨inter_subset_right,(show (S∩E.ordinary).card=2 by omega)⟩⟩⟩,?_⟩
    rw [ew,ez] at union
    rw [union_assoc] at union
    simpa only [four,singleton_union] using union

end QuartetPenalty.AnchorTree
