module
public import QuartetApprox.Extension
public import QuartetApprox.IndividualRequest
@[expose] public section
namespace QuartetApprox

/-- Actual edge clades of a distinctly labeled tree are laminar. -/
theorem edge_clades_laminar (B : Tree Nat) (unique : (labels B).Nodup)
    (e d : Finset Nat) (he : e∈edgeNames B) (hd : d∈edgeNames B) :
    e⊆d ∨ d⊆e ∨ Disjoint e d := by
  induction B with
  | tip x =>
    have heq : e={x} := by simpa [edgeNames] using he
    have hdq : d={x} := by simpa [edgeNames] using hd
    subst e; subst d
    exact Or.inl Finset.Subset.rfl
  | fork l r hl hr =>
    by_cases heroot : e=clade (.fork l r)
    · subst e
      exact Or.inr (Or.inl (edgeName_subset _ d hd))
    by_cases hdroot : d=clade (.fork l r)
    · subst d
      exact Or.inl (edgeName_subset _ e he)
    have helr : e∈edgeNames l ∨ e∈edgeNames r := by
      rcases List.mem_cons.mp he with hh | hh
      · exact False.elim (heroot hh)
      · exact List.mem_append.mp hh
    have hdlr : d∈edgeNames l ∨ d∈edgeNames r := by
      rcases List.mem_cons.mp hd with hh | hh
      · exact False.elim (hdroot hh)
      · exact List.mem_append.mp hh
    have disjoint := clades_disjoint l r unique
    rcases helr with hel | her <;> rcases hdlr with hdl | hdr
    · exact hl unique.of_append_left hel hdl
    · exact Or.inr (Or.inr (disjoint.mono (edgeName_subset l e hel) (edgeName_subset r d hdr)))
    · exact Or.inr (Or.inr (disjoint.symm.mono (edgeName_subset r e her) (edgeName_subset l d hdl)))
    · exact hr unique.of_append_right her hdr

/-- Distinct edges admit two anchors witnessing their different attachment relations. -/
theorem separating_anchors (B : Tree Nat) (unique : (labels B).Nodup)
    (e d : Finset Nat) (he : e∈edgeNames B) (hd : d∈edgeNames B) (different : e≠d) :
    ∃ a∈clade B, ∃ b∈clade B, a≠b ∧
      ((a∈e ∧ b∉e ∧ a∈d ∧ b∈d) ∨
       (a∈e ∧ b∈e ∧ a∈d ∧ b∉d) ∨
       (a∈e ∧ b∉e ∧ a∉d ∧ b∈d)) := by
  rcases edge_clades_laminar B unique e d he hd with sub | sub | apart
  · have hback : ¬d⊆e := fun h => different (Finset.Subset.antisymm sub h)
    obtain ⟨b,hbd,hbe⟩ := Finset.not_subset.mp hback
    obtain ⟨a,ha⟩ := edgeName_nonempty B e he
    refine ⟨a,edgeName_subset B e he ha,b,edgeName_subset B d hd hbd,?_,Or.inl ⟨ha,hbe,sub ha,hbd⟩⟩
    intro h
    subst b
    exact hbe ha
  · have hback : ¬e⊆d := fun h => different (Finset.Subset.antisymm h sub)
    obtain ⟨b,hbe,hbd⟩ := Finset.not_subset.mp hback
    obtain ⟨a,ha⟩ := edgeName_nonempty B d hd
    refine ⟨a,edgeName_subset B d hd ha,b,edgeName_subset B e he hbe,?_,Or.inr (Or.inl ⟨sub ha,hbe,ha,hbd⟩)⟩
    intro h
    subst b
    exact hbd ha
  · obtain ⟨a,ha⟩ := edgeName_nonempty B e he
    obtain ⟨b,hb⟩ := edgeName_nonempty B d hd
    have hbe : b∉e := fun h => Finset.disjoint_left.mp apart h hb
    have had : a∉d := fun h => Finset.disjoint_left.mp apart ha h
    refine ⟨a,edgeName_subset B e he ha,b,edgeName_subset B d hd hb,?_,Or.inr (Or.inr ⟨ha,hbe,had,hb⟩)⟩
    intro h
    subst b
    exact Finset.disjoint_left.mp apart ha hb

/-- A proper rooted query assigns three distinct singleton colors. -/
theorem queryColor_faithful (r : Request Nat) (proper : [r.close₁,r.close₂,r.far].Nodup) :
    (∀ x∈({r.close₁,r.close₂,r.far} : Finset Nat), ∃ i : Fin 3, queryColor r x=.one i) ∧
    (∀ x∈({r.close₁,r.close₂,r.far} : Finset Nat),
      ∀ y∈({r.close₁,r.close₂,r.far} : Finset Nat), queryColor r x=queryColor r y → x=y) := by
  have hn := List.nodup_cons.mp proper
  have h12 : r.close₁≠r.close₂ := by intro h; exact hn.1 (by simp [h])
  have h13 : r.close₁≠r.far := by intro h; exact hn.1 (by simp [h])
  have h23 : r.close₂≠r.far := by intro h; exact (List.nodup_cons.mp hn.2).1 (by simp [h])
  constructor
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0,by simp [queryColor]⟩
    · exact ⟨1,by simp [queryColor,Ne.symm h12]⟩
    · exact ⟨2,by simp [queryColor,Ne.symm h13,Ne.symm h23]⟩
  · intro x hx y hy heq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp_all [queryColor,Ne.symm h12,Ne.symm h13,Ne.symm h23]

theorem rootTag_of_query_summary (t : Tree Nat) (a b c : Nat) (i : Fin 3)
    (h : summarize (queryColor (Request.mk a b c 0)) t=.resolved i) :
    rootTag t a b c=i := by
  have hf : (fun y : Nat => if y=a then Fragment.one 0 else if y=b then Fragment.one 1
      else if y=c then Fragment.one 2 else Fragment.empty)=queryColor (Request.mk a b c 0) := by
    funext y
    rfl
  have hs := (congrArg (fun f => summarize f t) hf).trans h
  unfold rootTag
  rw [hs]

/-- Distinct attachment edges differ on an actual sorted two-anchor query. -/
theorem graft_edges_separated (B : Tree Nat) (unique : (labels B).Nodup)
    (e d : Finset Nat) (he : e∈edgeNames B) (hd : d∈edgeNames B) (different : e≠d)
    (x : Nat) (fresh : x∉clade B) :
    ∃ a∈clade B, ∃ b∈clade B, a≠b ∧
      tag (graftAt e x B) ([x,a,b].mergeSort (·≤·))≠
        tag (graftAt d x B) ([x,a,b].mergeSort (·≤·)) := by
  obtain ⟨a,haB,b,hbB,hab,relations⟩ := separating_anchors B unique e d he hd different
  refine ⟨a,haB,b,hbB,hab,?_⟩
  have hxa : x≠a := by intro h; subst x; exact fresh haB
  have hxb : x≠b := by intro h; subst x; exact fresh hbB
  let q := [x,a,b].mergeSort (·≤·)
  have perm : q.Perm [x,a,b] := List.mergeSort_perm _ _
  have hlen : q.length=3 := by simpa using perm.length_eq
  obtain ⟨u,v,w,hq⟩ := List.length_eq_three.mp hlen
  let r := Request.mk u v w 0
  let color := queryColor r
  have proper : [u,v,w].Nodup := by
    rw [← hq]
    exact perm.nodup_iff.mpr (by simp [hxa,hxb,hab])
  have hfaith := queryColor_faithful r proper
  have hxS : x∈({u,v,w} : Finset Nat) := by
    have hmem := perm.mem_iff.mpr (show x∈[x,a,b] by simp)
    simpa [hq] using hmem
  have haS : a∈({u,v,w} : Finset Nat) := by
    have hmem := perm.mem_iff.mpr (show a∈[x,a,b] by simp)
    simpa [hq] using hmem
  have hbS : b∈({u,v,w} : Finset Nat) := by
    have hmem := perm.mem_iff.mpr (show b∈[x,a,b] by simp)
    simpa [hq] using hmem
  obtain ⟨ix,hcx⟩ := hfaith.1 x hxS
  obtain ⟨ia,hca⟩ := hfaith.1 a haS
  obtain ⟨ib,hcb⟩ := hfaith.1 b hbS
  have hxib : ix≠ib := by
    intro h
    apply hxb
    apply hfaith.2 x hxS b hbS
    rw [hcx,hcb,h]
  have haib : ia≠ib := by
    intro h
    apply hab
    apply hfaith.2 a haS b hbS
    rw [hca,hcb,h]
  have cx : color x=.one ix := hcx
  have ca : color a=.one ia := hca
  have cb : color b=.one ib := hcb
  have supported : ∀ y∈labels B, y≠a → y≠b → color y=.empty := by
    intro y hy hya hyb
    have hnS : y∉({u,v,w} : Finset Nat) := by
      intro hyS
      have hyq : y∈q := by simpa [hq] using hyS
      have hyorig := perm.mem_iff.mp hyq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hyorig
      rcases hyorig with hyx | hyA | hyB
      · subst y; exact fresh (by simpa using hy)
      · exact hya hyA
      · exact hyb hyB
    by_contra h
    exact hnS ((queryColor_nonempty_iff r y).mp h)
  have tag_of (T : Tree Nat) (i : Fin 3) (hs : summarize color T=.resolved i) : tag T q=i := by
    rw [hq]
    apply rootTag_of_query_summary T u v w i
    exact hs
  change tag (graftAt e x B) q≠tag (graftAt d x B) q
  rcases relations with ⟨hae,hbe,had,hbd⟩ | ⟨hae,hbe,had,hbd⟩ | ⟨hae,hbe,had,hbd⟩
  · have hse := graft_outside_summary B e x a b color unique he fresh hae hbB hbe hab supported
    have hsd := graft_inside_summary B d x a b color unique hd fresh had hbd hab supported
    have hte : tag (graftAt e x B) q=ib := tag_of _ ib (by rw [hse,cx,ca,cb]; rfl)
    have htd : tag (graftAt d x B) q=ix := tag_of _ ix (by rw [hsd,cx,ca,cb]; rfl)
    rw [hte,htd]
    exact Ne.symm hxib
  · have hse := graft_inside_summary B e x a b color unique he fresh hae hbe hab supported
    have hsd := graft_outside_summary B d x a b color unique hd fresh had hbB hbd hab supported
    have hte : tag (graftAt e x B) q=ix := tag_of _ ix (by rw [hse,cx,ca,cb]; rfl)
    have htd : tag (graftAt d x B) q=ib := tag_of _ ib (by rw [hsd,cx,ca,cb]; rfl)
    rw [hte,htd]
    exact hxib
  · have hse := graft_outside_summary B e x a b color unique he fresh hae hbB hbe hab supported
    have hsd := graft_outside_summary B d x b a color unique hd fresh hbd haB had (Ne.symm hab)
      (fun y hy hneB hneA => supported y hy hneA hneB)
    have hte : tag (graftAt e x B) q=ib := tag_of _ ib (by rw [hse,cx,ca,cb]; rfl)
    have htd : tag (graftAt d x B) q=ia := tag_of _ ia (by rw [hsd,cx,ca,cb]; rfl)
    rw [hte,htd]
    exact Ne.symm haib

end QuartetApprox
