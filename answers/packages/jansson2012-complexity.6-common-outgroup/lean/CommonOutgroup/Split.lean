module

public import CommonOutgroup.Total

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

variable {V : Type*} [DecidableEq V] {M : Finset V}
    {U W Z X : Finset (Taxon V)} {x y z : Taxon V}

theorem mem_batch : (x,y,z) ∈ batch U Z ↔ x ∈ U ∧ y ∈ U ∧ x ≠ y ∧ z ∈ Z := by
  simp [batch,and_assoc]

theorem batch_card (U Z : Finset (Taxon V)) :
    (batch U Z).card = U.card * (U.card - 1) * Z.card := by
  have h : Function.Injective
      (fun p : (Taxon V × Taxon V) × Taxon V => (p.1.1,p.1.2,p.2)) := by
    rintro ⟨⟨x,y⟩,z⟩ ⟨⟨u,v⟩,w⟩ e
    simpa [and_assoc] using e
  rw [batch,card_image_of_injective _ h,card_product,offDiag_card,Nat.mul_sub_one]

theorem batch_disjoint (h : Disjoint U W) (Z X : Finset (Taxon V)) :
    Disjoint (batch U Z) (batch W X) := by
  apply disjoint_left.mpr
  rintro ⟨x,y,z⟩ ht ht'
  exact disjoint_left.mp h (mem_batch.mp ht).1 (mem_batch.mp ht').1

variable [Fintype V]

theorem two_clade_score (U W : Finset (Taxon V)) (h : Disjoint U W) :
    (shown {univ,U,W}).card =
      U.card * localWeight (Fintype.card (Taxon V)) U.card +
      W.card * localWeight (Fintype.card (Taxon V)) W.card := by
  have he : shown {univ,U,W} = batch U (univ \ U) ∪ batch W (univ \ W) := by
    ext ⟨x,y,z⟩
    simp [mem_shown,Displays,mem_batch]
    grind
  rw [he,card_union_of_disjoint (batch_disjoint h _ _),batch_card,batch_card,
    card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _),card_univ]
  simp [localWeight,mul_assoc]

theorem two_clade_input (M : Finset V) :
    listed (splitGraph M) =
      batch (M.image some) {none} ∪ batch ((univ \ M).image some) {none} := by
  ext ⟨x,y,z⟩
  cases x <;> cases y <;>
    simp [mem_listed,InputDisplay,splitGraph,mem_batch]
  grind

theorem disjoint_images (M : Finset V) :
    Disjoint (M.image some) ((univ \ M).image some) := by
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  simp [hv] at hx'

theorem two_clade_count (M : Finset V) :
    (listed (splitGraph M)).card = M.card * (M.card - 1) +
      (univ \ M).card * ((univ \ M).card - 1) := by
  rw [two_clade_input,card_union_of_disjoint (batch_disjoint (disjoint_images M) _ _),
    batch_card,batch_card,card_image_of_injective _ (Option.some_injective V),
    card_image_of_injective _ (Option.some_injective V)]
  simp

theorem split_covered (hm : 2 ≤ M.card) (ht : 2 ≤ (univ \ M).card) :
    Covered (splitGraph M) := by
  intro u
  by_cases h : u ∈ M
  · obtain ⟨v,hv,e⟩ := exists_mem_ne hm u
    exact ⟨v,e.symm,iff_of_true h hv⟩
  · obtain ⟨v,hv,e⟩ := exists_mem_ne ht u
    exact ⟨v,e.symm,iff_of_false h (mem_sdiff.mp hv).2⟩

omit [Fintype V] [DecidableEq V] in
theorem split_reach (M : Finset V) (u v : V) :
    Reach (splitGraph M) u v ↔ (u ∈ M ↔ v ∈ M) := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ he ih => exact ih.trans he.2
  · intro h
    by_cases e : u = v
    · exact e ▸ Relation.ReflTransGen.refl
    · exact .single ⟨e,h⟩

theorem split_component (M : Finset V) (u : V) :
    component (splitGraph M) u = if u ∈ M then M.image some else (univ \ M).image some := by
  classical
  ext x
  by_cases h : u ∈ M <;> cases x <;> simp [h,component,split_reach]

theorem split_run (hm : 2 ≤ M.card) (ht : 2 ≤ (univ \ M).card) :
    runBUILD (listed (splitGraph M)) = {univ,M.image some,(univ \ M).image some} := by
  have hn := card_le_univ M
  rw [common_run (split_covered hm ht) (by omega)]
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < M.card by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (univ \ M).card by omega)
  have he : univ.image (component (splitGraph M)) =
      {M.image some,(univ \ M).image some} := by
    ext U
    rw [mem_insert,mem_singleton]
    constructor
    · intro h
      obtain ⟨w,_,rfl⟩ := mem_image.mp h
      by_cases hw : w ∈ M <;> simp [split_component,hw]
    · rintro (rfl | rfl)
      · exact mem_image.mpr ⟨u,mem_univ _,by simp [split_component,hu]⟩
      · exact mem_image.mpr ⟨v,mem_univ _,by simp [split_component,(mem_sdiff.mp hv).2]⟩
  rw [buildHierarchy,he]

theorem split_consensus (hm : 2 ≤ M.card) (ht : 2 ≤ (univ \ M).card) :
    shown (canonical (V := V)) ∩ shown (runBUILD (listed (splitGraph M))) =
      listed (splitGraph M) := by
  rw [split_run hm ht]
  ext ⟨x,y,z⟩
  simp only [mem_inter,mem_shown,canonical_display,mem_listed]
  cases x <;> cases y <;>
    simp [Displays,InputDisplay,splitGraph]
  grind

theorem split_score (hm : 2 ≤ M.card) (ht : 2 ≤ (univ \ M).card) :
    (shown (runBUILD (listed (splitGraph M)))).card =
      M.card * localWeight (Fintype.card (Taxon V)) M.card +
      (univ \ M).card * localWeight (Fintype.card (Taxon V)) (univ \ M).card := by
  rw [split_run hm ht,two_clade_score _ _ (disjoint_images M),
    card_image_of_injective _ (Option.some_injective V),
    card_image_of_injective _ (Option.some_injective V)]

end

end CommonOutgroup
