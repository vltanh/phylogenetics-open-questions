module
public import QuartetApprox.QuartetDistance
@[expose] public section
namespace QuartetApprox

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem four_root_slide (a b c d : Fin 4) (proper : [a.val,b.val,c.val,d.val].Nodup) :
    let A := Tree.tip a.val
    let B := Tree.tip b.val
    let C := Tree.tip c.val
    let D := Tree.tip d.val
    (quartetTag (.fork (.fork (.fork A B) C) D) 0 1 2 3=
      quartetTag (.fork (.fork A B) (.fork C D)) 0 1 2 3) ∧
    (quartetTag (.fork (.fork A (.fork B C)) D) 0 1 2 3=
      quartetTag (.fork A (.fork (.fork B C) D)) 0 1 2 3) ∧
    (quartetTag (.fork (.fork A B) (.fork C D)) 0 1 2 3=
      quartetTag (.fork A (.fork B (.fork C D))) 0 1 2 3) := by
  decide +revert

/-- Sliding the degree-two root across an edge preserves the actual split. -/
theorem root_slide_four (A B C : Tree Nat) (valid : onLabels 4 (.fork (.fork A B) C)) :
    quartetTag (.fork (.fork A B) C) 0 1 2 3=
      quartetTag (.fork A (.fork B C)) 0 1 2 3 := by
  have ha := labels_length_pos A
  have hb := labels_length_pos B
  have hc := labels_length_pos C
  have hlen : (labels A).length+(labels B).length+(labels C).length=4 := by
    simpa [labels,Nat.add_assoc] using valid.length_eq
  by_cases hA : (labels A).length=2
  · obtain ⟨a,b,rfl⟩ := two_leaf_shape A hA
    obtain ⟨c,rfl⟩ := one_leaf_shape B (by simpa [labels] using show (labels B).length=1 by omega)
    obtain ⟨d,rfl⟩ := one_leaf_shape C (by simp only [labels,List.length_append,List.length_cons,List.length_nil] at hlen; omega)
    have hp : [a,b,c,d].Nodup := by simpa [labels] using nodup_onLabels 4 _ valid
    have hvals : ∀ x∈[a,b,c,d], x<4 := by
      intro x hx
      exact List.mem_range.mp (valid.mem_iff.mp (by simpa [labels] using hx))
    exact (four_root_slide ⟨a,hvals a (by simp)⟩ ⟨b,hvals b (by simp)⟩
      ⟨c,hvals c (by simp)⟩ ⟨d,hvals d (by simp)⟩ hp).1
  by_cases hB : (labels B).length=2
  · obtain ⟨a,rfl⟩ := one_leaf_shape A (by omega)
    obtain ⟨b,c,rfl⟩ := two_leaf_shape B hB
    obtain ⟨d,rfl⟩ := one_leaf_shape C (by simp only [labels,List.length_append,List.length_cons,List.length_nil] at hlen; omega)
    have hp : [a,b,c,d].Nodup := by simpa [labels] using nodup_onLabels 4 _ valid
    have hvals : ∀ x∈[a,b,c,d], x<4 := by
      intro x hx
      exact List.mem_range.mp (valid.mem_iff.mp (by simpa [labels] using hx))
    exact (four_root_slide ⟨a,hvals a (by simp)⟩ ⟨b,hvals b (by simp)⟩
      ⟨c,hvals c (by simp)⟩ ⟨d,hvals d (by simp)⟩ hp).2.1
  · obtain ⟨a,rfl⟩ := one_leaf_shape A (by omega)
    obtain ⟨b,rfl⟩ := one_leaf_shape B (by simp only [labels,List.length_cons,List.length_nil] at hlen; omega)
    obtain ⟨c,d,rfl⟩ := two_leaf_shape C (by simp only [labels,List.length_cons,List.length_nil] at hlen; omega)
    have hp : [a,b,c,d].Nodup := by simpa [labels] using nodup_onLabels 4 _ valid
    have hvals : ∀ x∈[a,b,c,d], x<4 := by
      intro x hx
      exact List.mem_range.mp (valid.mem_iff.mp (by simpa [labels] using hx))
    exact (four_root_slide ⟨a,hvals a (by simp)⟩ ⟨b,hvals b (by simp)⟩
      ⟨c,hvals c (by simp)⟩ ⟨d,hvals d (by simp)⟩ hp).2.2

theorem root_slide_named (A B C : Tree Nat) (a b c d : Nat)
    (proper : [a,b,c,d].Nodup) (valid : (labels (.fork (.fork A B) C)).Perm [a,b,c,d]) :
    quartetTag (.fork (.fork A B) C) a b c d=
      quartetTag (.fork A (.fork B C)) a b c d := by
  have hleft : ∀ x∈labels (.fork (.fork A B) C), x∈[a,b,c,d] := fun _ hx => valid.mem_iff.mp hx
  have hright : ∀ x∈labels (.fork A (.fork B C)), x∈[a,b,c,d] := by
    simpa only [labels,List.append_assoc] using hleft
  rw [quartetTag_encodeFour a b c d proper _ hleft,
    quartetTag_encodeFour a b c d proper _ hright]
  simpa only [substitute] using root_slide_four
    (substitute (fun i => .tip (encodeFour a b c i)) A)
    (substitute (fun i => .tip (encodeFour a b c i)) B)
    (substitute (fun i => .tip (encodeFour a b c i)) C)
    (encoded_four_valid a b c d proper _ valid)

theorem root_slide_query (n : Nat) (A B C : Tree Nat)
    (valid : onLabels n (.fork (.fork A B) C)) (quad : List Nat)
    (hquad : quad∈choose 4 (List.range n)) :
    tag (.fork (.fork A B) C) quad=tag (.fork A (.fork B C)) quad := by
  have hs := (mem_choose 4 _ _).mp hquad
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp hs.2
  have proper : [a,b,c,d].Nodup := List.nodup_range.sublist hs.1
  let Q : Finset Nat := [a,b,c,d].toFinset
  have ha : a∈Q := by simp [Q]
  have hb : b∈Q := by simp [Q]
  have hc : c∈Q := by simp [Q]
  have hd : d∈Q := by simp [Q]
  have hsub : Q⊆Finset.range n := by
    intro x hx
    exact Finset.mem_range.mpr (List.mem_range.mp (hs.1.subset (List.mem_toFinset.mp hx)))
  have validRight : onLabels n (.fork A (.fork B C)) := by
    simpa only [onLabels,labels,List.append_assoc] using valid
  obtain ⟨v,hv,hvc,hvn⟩ := backbone_restriction n _ valid Q hsub ⟨a,ha⟩
  obtain ⟨w,hw,hwc,hwn⟩ := backbone_restriction n _ validRight Q hsub ⟨a,ha⟩
  have hvp : (labels v).Perm [a,b,c,d] := by
    apply (List.perm_ext_iff_of_nodup hvn proper).mpr
    intro x
    rw [← mem_clade,hvc]
    exact List.mem_toFinset
  change quartetTag _ a b c d=quartetTag _ a b c d
  rw [← quartetTag_prune Q _ v hv a b c d ha hb hc hd,
    ← quartetTag_prune Q _ w hw a b c d ha hb hc hd]
  cases hpa : prune (fun x => decide (x∈Q)) A <;>
    cases hpb : prune (fun x => decide (x∈Q)) B <;>
    cases hpc : prune (fun x => decide (x∈Q)) C <;>
    simp only [prune,hpa,hpb,hpc] at hv hw
  all_goals first
    | (cases hv <;> cases hw <;> rfl)
    | (cases hv; cases hw; exact root_slide_named _ _ _ a b c d proper hvp)

theorem quartetTag_summary_congr (t u : Tree Nat)
    (h : ∀ f : Nat → Fragment, summarize f t=summarize f u) (a b c d : Nat) :
    quartetTag t a b c d=quartetTag u a b c d := by
  apply quartetTag_congr_queries
  intro x _ y _ z _
  exact rootTag_congr_summaries t u x y z (h _)

theorem quartet_query_summary_congr (t u : Tree Nat)
    (h : ∀ f : Nat → Fragment, summarize f t=summarize f u)
    (quad : List Nat) (length : quad.length=4) : tag t quad=tag u quad := by
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp length
  exact quartetTag_summary_congr t u h a b c d

/-- Root movement along a genuine anchor path, including exact quartet tags. -/
theorem root_on_leaf (n a : Nat) (A B : Tree Nat)
    (valid : onLabels n (.fork A B)) (present : a∈clade A) :
    ∃ T : Tree Nat, onLabels n (.fork (.tip a) T) ∧
      ∀ quad∈choose 4 (List.range n), tag (.fork (.tip a) T) quad=tag (.fork A B) quad := by
  induction A generalizing B with
  | tip x =>
    have hax : a=x := by simpa using present
    subst a
    exact ⟨B,valid,fun _ _ => rfl⟩
  | fork l r hl hr =>
    by_cases hal : a∈clade l
    · have hvalid : onLabels n (.fork l (.fork r B)) := by
        simpa only [onLabels,labels,List.append_assoc] using valid
      obtain ⟨T,hT,hqueries⟩ := hl (.fork r B) hvalid hal
      refine ⟨T,hT,?_⟩
      intro quad hquad
      exact (hqueries quad hquad).trans (root_slide_query n l r B valid quad hquad).symm
    · have har : a∈clade r := (Finset.mem_union.mp (show a∈clade l∪clade r by simpa using present)).resolve_left hal
      have hswap : (labels (.fork (.fork r l) B)).Perm (labels (.fork (.fork l r) B)) := by
        exact (List.perm_append_comm.append (List.Perm.refl (labels B)))
      have hvalid : onLabels n (.fork r (.fork l B)) := by
        simpa only [onLabels,labels,List.append_assoc] using hswap.trans valid
      obtain ⟨T,hT,hqueries⟩ := hr (.fork l B) hvalid har
      refine ⟨T,hT,?_⟩
      intro quad hquad
      have hswaptag : tag (.fork (.fork l r) B) quad=tag (.fork (.fork r l) B) quad := by
        apply quartet_query_summary_congr _ _ _ quad ((mem_choose 4 _ _).mp hquad).2
        intro f
        simp only [summarize]
        rw [combine_commutative (summarize f l) (summarize f r)]
      have hslide := root_slide_query n r l B (hswap.trans valid) quad hquad
      exact (hqueries quad hquad).trans (hslide.symm.trans hswaptag.symm)

/-- Every comparator can be rooted next to any chosen leaf without changing
its displayed unrooted quartet on any input query. -/
theorem anchored_comparator (n a : Nat) (hn : 2≤n) (t : Tree Nat)
    (valid : onLabels n t) (present : a∈Finset.range n) :
    ∃ T : Tree Nat, onLabels n (.fork (.tip a) T) ∧
      ∀ quad∈choose 4 (List.range n), tag (.fork (.tip a) T) quad=tag t quad := by
  have hat : a∈clade t := by rw [clade_onLabels n t valid]; exact present
  cases t with
  | tip x =>
    have hlen := valid.length_eq
    simp only [labels,List.length_cons,List.length_nil,List.length_range] at hlen
    omega
  | fork A B =>
    rcases Finset.mem_union.mp (show a∈clade A∪clade B by simpa using hat) with ha | hb
    · exact root_on_leaf n a A B valid ha
    · have hswap : onLabels n (.fork B A) := List.perm_append_comm.trans valid
      obtain ⟨T,hT,hqueries⟩ := root_on_leaf n a B A hswap hb
      refine ⟨T,hT,?_⟩
      intro quad hquad
      apply (hqueries quad hquad).trans
      apply quartet_query_summary_congr _ _ _ quad ((mem_choose 4 _ _).mp hquad).2
      intro f
      exact combine_commutative _ _

end QuartetApprox
