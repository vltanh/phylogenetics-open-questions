module
public import QuartetApprox.Geometry
@[expose] public section
namespace QuartetApprox

/-- The first branching point of the anchored restriction, or its sole anchor. -/
def anchorCrown (A : Finset Nat) : Tree Nat → Tree Nat
  | .tip x => .tip x
  | .fork a b =>
    if (A∩clade a).Nonempty then
      if (A∩clade b).Nonempty then .fork a b else anchorCrown A a
    else if (A∩clade b).Nonempty then anchorCrown A b else .fork a b

theorem crown_clade_subset (A : Finset Nat) (t : Tree Nat) :
    clade (anchorCrown A t) ⊆ clade t := by
  induction t with
  | tip x => exact Finset.Subset.rfl
  | fork a b ha hb =>
    simp only [anchorCrown]
    split
    · split
      · exact Finset.Subset.rfl
      · exact ha.trans (by simp)
    · split
      · exact hb.trans (by simp)
      · exact Finset.Subset.rfl

/-- The crown occupies a contiguous interval in the depth-first leaf order. -/
theorem crown_interval (A : Finset Nat) (t : Tree Nat) :
    ∃ pre post : List Nat, labels t=pre++labels (anchorCrown A t)++post := by
  induction t with
  | tip x => exact ⟨[],[], by simp [anchorCrown]⟩
  | fork a b ha hb =>
    simp only [anchorCrown]
    split
    · split
      · exact ⟨[],[],by simp⟩
      · obtain ⟨pre,post,h⟩ := ha
        refine ⟨pre,post++labels b,?_⟩
        simp only [labels]
        rw [h]
        simp [List.append_assoc]
    · split
      · obtain ⟨pre,post,h⟩ := hb
        refine ⟨labels a++pre,post,?_⟩
        simp only [labels]
        rw [h]
        simp [List.append_assoc]
      · exact ⟨[],[],by simp⟩

/-- Following the anchored path loses no anchor. -/
theorem crown_anchors (A : Finset Nat) (t : Tree Nat) :
    A∩clade (anchorCrown A t)=A∩clade t := by
  induction t with
  | tip x => rfl
  | fork a b ha hb =>
    simp only [anchorCrown]
    split
    · split
      · rfl
      · rename_i hnonempty hempty
        have hz : A∩clade b=∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
        rw [ha,clade_fork,Finset.inter_union_distrib_left,hz,Finset.union_empty]
    · split
      · rename_i hempty hnonempty
        have hz : A∩clade a=∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
        rw [hb,clade_fork,Finset.inter_union_distrib_left,hz,Finset.empty_union]
      · rfl

/-- The stem group is exactly the leaves outside its first anchored crown. -/
theorem root_place_iff_outside_crown (A : Finset Nat) (t : Tree Nat)
    (unique : (labels t).Nodup) (anchored : (A∩clade t).Nonempty)
    (x : Nat) (present : x∈clade t) (notAnchor : x∉A) :
    truePlace A x t=A∩clade t ↔ x∉clade (anchorCrown A t) := by
  induction t generalizing x with
  | tip y =>
    have hxy : x=y := by simpa using present
    subst x
    obtain ⟨z,hz⟩ := anchored
    have hzy : z=y := by simpa using (Finset.mem_inter.mp hz).2
    subst z
    exact False.elim (notAnchor (Finset.mem_inter.mp hz).1)
  | fork a b ha hb =>
    have hda : (labels a).Nodup := unique.of_append_left
    have hdb : (labels b).Nodup := unique.of_append_right
    have hd := clades_disjoint a b unique
    have hp : x∈clade a ∨ x∈clade b := by simpa using present
    by_cases hA : (A∩clade a).Nonempty
    · by_cases hB : (A∩clade b).Nonempty
      · have hne : truePlace A x (.fork a b)≠A∩clade (.fork a b) := by
          intro heq
          rcases hp with hxa | hxb
          · rw [truePlace,ite_eq_left ⟨hxa,hA⟩] at heq
            obtain ⟨z,hz⟩ := hB
            have hz' := Finset.mem_inter.mp hz
            have hzroot : z∈A∩clade (.fork a b) :=
              Finset.mem_inter.mpr ⟨hz'.1,by simp [hz'.2]⟩
            rw [← heq] at hzroot
            have hza := (Finset.mem_inter.mp (truePlace_subset A x a hzroot)).2
            exact Finset.disjoint_left.mp hd hza hz'.2
          · have hna : x∉clade a := fun hx => Finset.disjoint_left.mp hd hx hxb
            rw [truePlace,ite_eq_right (fun h => hna h.1),ite_eq_left ⟨hxb,hB⟩] at heq
            obtain ⟨z,hz⟩ := hA
            have hz' := Finset.mem_inter.mp hz
            have hzroot : z∈A∩clade (.fork a b) :=
              Finset.mem_inter.mpr ⟨hz'.1,by simp [hz'.2]⟩
            rw [← heq] at hzroot
            have hzb := (Finset.mem_inter.mp (truePlace_subset A x b hzroot)).2
            exact Finset.disjoint_left.mp hd hz'.2 hzb
        rw [anchorCrown,ite_eq_left hA,ite_eq_left hB]
        exact iff_of_false hne (fun h => h present)
      · have hzB : A∩clade b=∅ := Finset.not_nonempty_iff_eq_empty.mp hB
        have hroot : A∩clade (.fork a b)=A∩clade a := by
          rw [clade_fork,Finset.inter_union_distrib_left,hzB,Finset.union_empty]
        rw [anchorCrown,ite_eq_left hA,ite_eq_right hB]
        rcases hp with hxa | hxb
        · rw [truePlace,ite_eq_left ⟨hxa,hA⟩,hroot]
          exact ha hda hA x hxa notAnchor
        · have hna : x∉clade a := fun hx => Finset.disjoint_left.mp hd hx hxb
          have hnc : x∉clade (anchorCrown A a) := fun hx => hna (crown_clade_subset A a hx)
          rw [truePlace,ite_eq_right (fun h => hna h.1),ite_eq_right (fun h => hB h.2)]
          exact ⟨fun _ => hnc,fun _ => rfl⟩
    · by_cases hB : (A∩clade b).Nonempty
      · have hzA : A∩clade a=∅ := Finset.not_nonempty_iff_eq_empty.mp hA
        have hroot : A∩clade (.fork a b)=A∩clade b := by
          rw [clade_fork,Finset.inter_union_distrib_left,hzA,Finset.empty_union]
        rw [anchorCrown,ite_eq_right hA,ite_eq_left hB]
        rcases hp with hxa | hxb
        · have hnb : x∉clade b := fun hx => Finset.disjoint_left.mp hd hxa hx
          have hnc : x∉clade (anchorCrown A b) := fun hx => hnb (crown_clade_subset A b hx)
          rw [truePlace,ite_eq_right (fun h => hA h.2),ite_eq_right (fun h => hnb h.1)]
          exact ⟨fun _ => hnc,fun _ => rfl⟩
        · rw [truePlace,ite_eq_right (fun h => hA h.2),ite_eq_left ⟨hxb,hB⟩,hroot]
          exact hb hdb hB x hxb notAnchor
      · have hzA : A∩clade a=∅ := Finset.not_nonempty_iff_eq_empty.mp hA
        have hzB : A∩clade b=∅ := Finset.not_nonempty_iff_eq_empty.mp hB
        exfalso
        simp [clade_fork,Finset.inter_union_distrib_left,hzA,hzB] at anchored

/-- Every contiguous run without anchors has length at most w. -/
def AnchorGapBound (A : Finset Nat) (xs : List Nat) (w : Nat) : Prop :=
  ∀ pre middle post : List Nat, xs=pre++middle++post →
    (∀ x∈middle, x∉A) → middle.length≤w

def attachmentGroup (A : Finset Nat) (t : Tree Nat) (e : Finset Nat) : Finset Nat :=
  (clade t \ A).filter (fun x => truePlace A x t=e)

/-- The two anchor-free runs around the crown bound the stem group. -/
theorem root_group_bound (A : Finset Nat) (t : Tree Nat) (w : Nat)
    (unique : (labels t).Nodup) (anchored : (A∩clade t).Nonempty)
    (gaps : AnchorGapBound A (labels t) w) :
    (attachmentGroup A t (A∩clade t)).card≤2*w := by
  obtain ⟨pre,post,horder⟩ := crown_interval A t
  have outside_free (xs : List Nat) (side : xs=pre ∨ xs=post) : ∀ x∈xs, x∉A := by
    intro x hx hA
    have htree : x∈clade t := by
      apply (mem_clade x t).mpr
      rw [horder]
      rcases side with rfl | rfl <;> simp [hx]
    have hcrown : x∈labels (anchorCrown A t) := by
      have hh : x∈A∩clade t := Finset.mem_inter.mpr ⟨hA,htree⟩
      rw [← crown_anchors A t] at hh
      exact (mem_clade x _).mp (Finset.mem_inter.mp hh).2
    have hcount := List.nodup_iff_count_le_one.mp unique x
    have hmid := List.count_pos_iff.mpr hcrown
    have hside := List.count_pos_iff.mpr hx
    rw [horder] at hcount
    simp only [List.count_append] at hcount
    rcases side with rfl | rfl <;> omega
  have hpre : pre.length≤w := gaps [] pre (labels (anchorCrown A t)++post)
    (by simpa using horder) (outside_free pre (Or.inl rfl))
  have hpost : post.length≤w := gaps (pre++labels (anchorCrown A t)) post []
    (by simpa [List.append_assoc] using horder) (outside_free post (Or.inr rfl))
  have hsub : attachmentGroup A t (A∩clade t) ⊆ pre.toFinset∪post.toFinset := by
    intro x hx
    have hh := Finset.mem_filter.mp hx
    have hparts := Finset.mem_sdiff.mp hh.1
    have hno := (root_place_iff_outside_crown A t unique anchored x hparts.1 hparts.2).mp hh.2
    have hnot : x∉labels (anchorCrown A t) := by simpa using hno
    have hmem : x∈labels t := by simpa using hparts.1
    rw [horder] at hmem
    have hxparts : x∈pre ∨ x∈labels (anchorCrown A t) ∨ x∈post := by simpa using hmem
    rcases hxparts with hp | hm | hs
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hp)
    · exact False.elim (hnot hm)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hs)
  calc
    _ ≤ (pre.toFinset∪post.toFinset).card := Finset.card_le_card hsub
    _ ≤ pre.toFinset.card+post.toFinset.card := Finset.card_union_le _ _
    _ ≤ pre.length+post.length := Nat.add_le_add (List.toFinset_card_le pre) (List.toFinset_card_le post)
    _ ≤ _ := by omega

theorem gapBound_left (A : Finset Nat) (xs ys : List Nat) (w : Nat)
    (h : AnchorGapBound A (xs++ys) w) : AnchorGapBound A xs w := by
  intro pre mid post heq free
  exact h pre mid (post++ys) (by rw [heq]; simp [List.append_assoc]) free

theorem gapBound_right (A : Finset Nat) (xs ys : List Nat) (w : Nat)
    (h : AnchorGapBound A (xs++ys) w) : AnchorGapBound A ys w := by
  intro pre mid post heq free
  exact h (xs++pre) mid post (by rw [heq]; simp [List.append_assoc]) free

/-- A non-stem edge in the left restriction receives no right-subtree leaf. -/
theorem group_subset_left (A : Finset Nat) (a b : Tree Nat) (e : Finset Nat)
    (unique : (labels (.fork a b)).Nodup) (nonempty : e.Nonempty)
    (sub : e⊆A∩clade a) (notRoot : e≠A∩clade (.fork a b)) :
    attachmentGroup A (.fork a b) e ⊆ attachmentGroup A a e := by
  have hA : (A∩clade a).Nonempty := by
    obtain ⟨z,hz⟩ := nonempty
    exact ⟨z,sub hz⟩
  have hd := clades_disjoint a b unique
  intro x hx
  have hh := Finset.mem_filter.mp hx
  have hp := Finset.mem_sdiff.mp hh.1
  have hm : x∈clade a ∨ x∈clade b := by simpa using hp.1
  rcases hm with hxa | hxb
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨hxa,hp.2⟩,?_⟩
    have heq := hh.2
    rw [truePlace,ite_eq_left ⟨hxa,hA⟩] at heq
    exact heq
  · have hna : x∉clade a := fun hy => Finset.disjoint_left.mp hd hy hxb
    have heq := hh.2
    by_cases hB : (A∩clade b).Nonempty
    · rw [truePlace,ite_eq_right (fun h => hna h.1),ite_eq_left ⟨hxb,hB⟩] at heq
      obtain ⟨z,hz⟩ := nonempty
      have hzA := (Finset.mem_inter.mp (sub hz)).2
      have hzplace : z∈truePlace A x b := by rw [heq]; exact hz
      have hzB := (Finset.mem_inter.mp (truePlace_subset A x b hzplace)).2
      exact False.elim (Finset.disjoint_left.mp hd hzA hzB)
    · rw [truePlace,ite_eq_right (fun h => hna h.1),ite_eq_right (fun h => hB h.2)] at heq
      exact False.elim (notRoot heq.symm)

/-- The symmetric non-stem restriction for a right-subtree edge. -/
theorem group_subset_right (A : Finset Nat) (a b : Tree Nat) (e : Finset Nat)
    (unique : (labels (.fork a b)).Nodup) (nonempty : e.Nonempty)
    (sub : e⊆A∩clade b) (notRoot : e≠A∩clade (.fork a b)) :
    attachmentGroup A (.fork a b) e ⊆ attachmentGroup A b e := by
  have hB : (A∩clade b).Nonempty := by
    obtain ⟨z,hz⟩ := nonempty
    exact ⟨z,sub hz⟩
  have hd := clades_disjoint a b unique
  intro x hx
  have hh := Finset.mem_filter.mp hx
  have hp := Finset.mem_sdiff.mp hh.1
  have hm : x∈clade a ∨ x∈clade b := by simpa using hp.1
  rcases hm with hxa | hxb
  · have hnb : x∉clade b := fun hy => Finset.disjoint_left.mp hd hxa hy
    have heq := hh.2
    by_cases hA : (A∩clade a).Nonempty
    · rw [truePlace,ite_eq_left ⟨hxa,hA⟩] at heq
      obtain ⟨z,hz⟩ := nonempty
      have hzB := (Finset.mem_inter.mp (sub hz)).2
      have hzplace : z∈truePlace A x a := by rw [heq]; exact hz
      have hzA := (Finset.mem_inter.mp (truePlace_subset A x a hzplace)).2
      exact False.elim (Finset.disjoint_left.mp hd hzA hzB)
    · rw [truePlace,ite_eq_right (fun h => hA h.2),ite_eq_right (fun h => hnb h.1)] at heq
      exact False.elim (notRoot heq.symm)
  · have hna : x∉clade a := fun hy => Finset.disjoint_left.mp hd hy hxb
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨hxb,hp.2⟩,?_⟩
    have heq := hh.2
    rw [truePlace,ite_eq_right (fun h => hna h.1),ite_eq_left ⟨hxb,hB⟩] at heq
    exact heq

/-- Every non-root edge of a pruned fork belongs to a pruned child. -/
theorem nonroot_edge_child (A : Finset Nat) (a b u : Tree Nat)
    (hp : prune (fun x => decide (x∈A)) (.fork a b)=some u)
    (e : Finset Nat) (he : e∈edgeNames u) (notRoot : e≠A∩clade (.fork a b)) :
    (∃ v, prune (fun x => decide (x∈A)) a=some v ∧ e∈edgeNames v) ∨
    (∃ v, prune (fun x => decide (x∈A)) b=some v ∧ e∈edgeNames v) := by
  cases hpa : prune (fun x => decide (x∈A)) a with
  | none =>
    cases hpb : prune (fun x => decide (x∈A)) b with
    | none => simp [prune,hpa,hpb] at hp
    | some v =>
      have heq : v=u := by simpa [prune,hpa,hpb] using hp
      subst u
      exact Or.inr ⟨v,rfl,he⟩
  | some v =>
    cases hpb : prune (fun x => decide (x∈A)) b with
    | none =>
      have heq : v=u := by simpa [prune,hpa,hpb] using hp
      subst u
      exact Or.inl ⟨v,rfl,he⟩
    | some w =>
      have heq : Tree.fork v w=u := by simpa [prune,hpa,hpb] using hp
      subst u
      have hclade := clade_of_prune A (.fork a b) (.fork v w) hp
      rcases List.mem_cons.mp he with hroot | hkids
      · exact False.elim (notRoot (hroot.trans hclade))
      · rcases List.mem_append.mp hkids with hv | hw
        · exact Or.inl ⟨v,rfl,hv⟩
        · exact Or.inr ⟨w,rfl,hw⟩

/-- Every attachment group has at most two anchor-free DFS runs. -/
theorem attachment_groups_bound (A : Finset Nat) (t u : Tree Nat) (w : Nat)
    (unique : (labels t).Nodup) (hp : prune (fun x => decide (x∈A)) t=some u)
    (gaps : AnchorGapBound A (labels t) w) (e : Finset Nat) (he : e∈edgeNames u) :
    (attachmentGroup A t e).card≤2*w := by
  induction t generalizing u e with
  | tip x =>
    simp only [prune] at hp
    split at hp
    · rename_i hkeep
      have hxA : x∈A := of_decide_eq_true hkeep
      have heq : Tree.tip x=u := Option.some.inj hp
      subst u
      have heq : e={x} := by simpa [edgeNames] using he
      subst e
      have hz : ({x} : Finset Nat) \ A=∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr (by simpa using hxA)
      simp only [attachmentGroup,clade_tip,hz,Finset.filter_empty,Finset.card_empty]
      omega
    · contradiction
  | fork a b ha hb =>
    have anchored : (A∩clade (.fork a b)).Nonempty := by
      rw [← clade_of_prune A (.fork a b) u hp]
      exact clade_nonempty u
    by_cases hroot : e=A∩clade (.fork a b)
    · subst e
      exact root_group_bound A (.fork a b) w unique anchored gaps
    · rcases nonroot_edge_child A a b u hp e he hroot with hl | hr
      · obtain ⟨v,hv,hev⟩ := hl
        have sub : e⊆A∩clade a := by
          rw [← clade_of_prune A a v hv]
          exact edgeName_subset v e hev
        calc
          _ ≤ (attachmentGroup A a e).card := Finset.card_le_card
            (group_subset_left A a b e unique (edgeName_nonempty v e hev) sub hroot)
          _ ≤ _ := ha v unique.of_append_left hv (gapBound_left A (labels a) (labels b) w gaps) e hev
      · obtain ⟨v,hv,hev⟩ := hr
        have sub : e⊆A∩clade b := by
          rw [← clade_of_prune A b v hv]
          exact edgeName_subset v e hev
        calc
          _ ≤ (attachmentGroup A b e).card := Finset.card_le_card
            (group_subset_right A a b e unique (edgeName_nonempty v e hev) sub hroot)
          _ ≤ _ := hb v unique.of_append_right hv (gapBound_right A (labels a) (labels b) w gaps) e hev

end QuartetApprox
