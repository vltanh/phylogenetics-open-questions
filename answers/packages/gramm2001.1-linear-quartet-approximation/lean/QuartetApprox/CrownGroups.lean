module
public import QuartetApprox.CrownContext
public import QuartetApprox.Extension
@[expose] public section
namespace QuartetApprox

theorem prune_none_of_unanchored (A : Finset Nat) (t : Tree Nat)
    (h : ¬(A∩clade t).Nonempty) : prune (fun x => decide (x∈A)) t=none := by
  cases hp : prune (fun x => decide (x∈A)) t with
  | none => rfl
  | some B =>
    have heq := clade_of_prune A t B hp
    exact False.elim (h (heq ▸ clade_nonempty B))

theorem prune_some_of_anchored (A : Finset Nat) (t : Tree Nat)
    (h : (A∩clade t).Nonempty) : ∃ B, prune (fun x => decide (x∈A)) t=some B := by
  cases hp : prune (fun x => decide (x∈A)) t with
  | none =>
    have heq := clade_of_prune_none A t hp
    exact False.elim (Finset.not_nonempty_empty (heq ▸ h))
  | some B => exact ⟨B,rfl⟩

theorem crown_prune (A : Finset Nat) (t : Tree Nat) :
    prune (fun x => decide (x∈A)) (anchorCrown A t)=prune (fun x => decide (x∈A)) t := by
  induction t with
  | tip x => rfl
  | fork l r hl hr =>
    simp only [anchorCrown]
    split
    · split
      · rfl
      · rename_i hL hR
        rw [hl]
        simp only [prune,prune_none_of_unanchored A r hR]
        cases prune (fun x => decide (x∈A)) l <;> rfl
    · split
      · rename_i hL hR
        rw [hr]
        simp only [prune,prune_none_of_unanchored A l hL]
      · rfl

theorem crown_branch_anchored (A : Finset Nat) (t : Tree Nat)
    (anchored : (A∩clade t).Nonempty) (l r : Tree Nat)
    (hc : anchorCrown A t=.fork l r) : (A∩clade l).Nonempty ∧ (A∩clade r).Nonempty := by
  induction t with
  | tip x => simp [anchorCrown] at hc
  | fork s u hs hu =>
    by_cases hS : (A∩clade s).Nonempty
    · by_cases hU : (A∩clade u).Nonempty
      · simp only [anchorCrown,hS,hU,ite_true] at hc
        cases hc
        exact ⟨hS,hU⟩
      · apply hs hS
        simpa only [anchorCrown,hS,hU,ite_true,ite_false] using hc
    · by_cases hU : (A∩clade u).Nonempty
      · apply hu hU
        simpa only [anchorCrown,hS,hU,ite_true,ite_false] using hc
      · obtain ⟨x,hx⟩ := anchored
        have hx' := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp (show x∈clade s∪clade u by simpa using hx'.2) with hxS | hxU
        · exact False.elim (hS ⟨x,Finset.mem_inter.mpr ⟨hx'.1,hxS⟩⟩)
        · exact False.elim (hU ⟨x,Finset.mem_inter.mpr ⟨hx'.1,hxU⟩⟩)

theorem truePlace_crown (A : Finset Nat) (t : Tree Nat) (x : Nat)
    (hx : x∈clade (anchorCrown A t)) : truePlace A x t=truePlace A x (anchorCrown A t) := by
  induction t with
  | tip y => rfl
  | fork l r hl hr =>
    by_cases hL : (A∩clade l).Nonempty
    · by_cases hR : (A∩clade r).Nonempty
      · simp only [anchorCrown,hL,hR,ite_true]
      · have hxc : x∈clade (anchorCrown A l) := by simpa only [anchorCrown,hL,hR,ite_true,ite_false] using hx
        have hxl := crown_clade_subset A l hxc
        rw [anchorCrown,ite_eq_left hL,ite_eq_right hR]
        rw [truePlace,ite_eq_left ⟨hxl,hL⟩]
        exact hl hxc
    · by_cases hR : (A∩clade r).Nonempty
      · have hxc : x∈clade (anchorCrown A r) := by simpa only [anchorCrown,hL,hR,ite_true,ite_false] using hx
        have hxr := crown_clade_subset A r hxc
        rw [anchorCrown,ite_eq_right hL,ite_eq_left hR]
        rw [truePlace,ite_eq_right (fun h => hL h.2),ite_eq_left ⟨hxr,hR⟩]
        exact hr hxc
      · simp only [anchorCrown,hL,hR,ite_false]

theorem group_crown_nonroot (A : Finset Nat) (t : Tree Nat) (unique : (labels t).Nodup)
    (anchored : (A∩clade t).Nonempty) (e : Finset Nat) (notRoot : e≠A∩clade t) :
    attachmentGroup A t e=attachmentGroup A (anchorCrown A t) e := by
  ext x
  simp only [attachmentGroup,Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hx,hna⟩,hp⟩
    have hxc : x∈clade (anchorCrown A t) := by
      by_contra h
      have heq := (root_place_iff_outside_crown A t unique anchored x hx hna).mpr h
      exact notRoot (hp.symm.trans heq)
    exact ⟨⟨hxc,hna⟩,(truePlace_crown A t x hxc).symm.trans hp⟩
  · rintro ⟨⟨hx,hna⟩,hp⟩
    exact ⟨⟨crown_clade_subset A t hx,hna⟩,(truePlace_crown A t x hx).trans hp⟩

theorem group_child_left_subset (A : Finset Nat) (l r : Tree Nat)
    (anchored : (A∩clade l).Nonempty) (e : Finset Nat) :
    attachmentGroup A l e⊆attachmentGroup A (.fork l r) e := by
  intro x hx
  obtain ⟨⟨hxl,hna⟩,hp⟩ := show (x∈clade l ∧ x∉A) ∧ truePlace A x l=e by simpa [attachmentGroup] using hx
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_sdiff.mpr ⟨by simp [hxl],hna⟩,?_⟩
  rw [truePlace,ite_eq_left ⟨hxl,anchored⟩,hp]

theorem group_child_right_subset (A : Finset Nat) (l r : Tree Nat)
    (unique : (labels (.fork l r)).Nodup) (anchored : (A∩clade r).Nonempty) (e : Finset Nat) :
    attachmentGroup A r e⊆attachmentGroup A (.fork l r) e := by
  intro x hx
  obtain ⟨⟨hxr,hna⟩,hp⟩ := show (x∈clade r ∧ x∉A) ∧ truePlace A x r=e by simpa [attachmentGroup] using hx
  have hnl : x∉clade l := fun h => Finset.disjoint_left.mp (clades_disjoint l r unique) h hxr
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_sdiff.mpr ⟨by simp [hxr],hna⟩,?_⟩
  rw [truePlace,ite_eq_right (fun h => hnl h.1),ite_eq_left ⟨hxr,anchored⟩,hp]

theorem crown_restriction (A : Finset Nat) (t B : Tree Nat)
    (hp : prune (fun x => decide (x∈A)) t=some B) :
    match B with
    | .tip x => anchorCrown A t=.tip x
    | .fork L R => ∃ l r, anchorCrown A t=.fork l r ∧
        prune (fun x => decide (x∈A)) l=some L ∧ prune (fun x => decide (x∈A)) r=some R := by
  have anchored : (A∩clade t).Nonempty := (clade_of_prune A t B hp) ▸ clade_nonempty B
  have hpC : prune (fun x => decide (x∈A)) (anchorCrown A t)=some B := (crown_prune A t).trans hp
  cases hc : anchorCrown A t with
  | tip x =>
    by_cases hx : x∈A
    · simp only [hc,prune,hx,decide_true,ite_true,Option.some.injEq] at hpC
      subst B
      rfl
    · simp [hc,prune,hx] at hpC
  | fork l r =>
    have hanchors := crown_branch_anchored A t anchored l r hc
    obtain ⟨L,hL⟩ := prune_some_of_anchored A l hanchors.1
    obtain ⟨R,hR⟩ := prune_some_of_anchored A r hanchors.2
    simp only [hc,prune,hL,hR,Option.some.injEq] at hpC
    subst B
    exact ⟨l,r,rfl,hL,hR⟩

theorem group_child_left_eq (A : Finset Nat) (l r L : Tree Nat)
    (unique : (labels (.fork l r)).Nodup) (hp : prune (fun x => decide (x∈A)) l=some L)
    (e : Finset Nat) (he : e∈edgeNames L) (notRoot : e≠A∩clade (.fork l r)) :
    attachmentGroup A (.fork l r) e=attachmentGroup A l e := by
  have sub : e⊆A∩clade l := by rw [← clade_of_prune A l L hp]; exact edgeName_subset L e he
  have nonempty := edgeName_nonempty L e he
  have anchored : (A∩clade l).Nonempty := by obtain ⟨x,hx⟩ := nonempty; exact ⟨x,sub hx⟩
  exact Finset.Subset.antisymm (group_subset_left A l r e unique nonempty sub notRoot)
    (group_child_left_subset A l r anchored e)

theorem group_child_right_eq (A : Finset Nat) (l r R : Tree Nat)
    (unique : (labels (.fork l r)).Nodup) (hp : prune (fun x => decide (x∈A)) r=some R)
    (e : Finset Nat) (he : e∈edgeNames R) (notRoot : e≠A∩clade (.fork l r)) :
    attachmentGroup A (.fork l r) e=attachmentGroup A r e := by
  have sub : e⊆A∩clade r := by rw [← clade_of_prune A r R hp]; exact edgeName_subset R e he
  have nonempty := edgeName_nonempty R e he
  have anchored : (A∩clade r).Nonempty := by obtain ⟨x,hx⟩ := nonempty; exact ⟨x,sub hx⟩
  exact Finset.Subset.antisymm (group_subset_right A l r e unique nonempty sub notRoot)
    (group_child_right_subset A l r unique anchored e)

end QuartetApprox
