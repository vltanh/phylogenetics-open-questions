module
public import QuartetApprox.SmallTrees
public import QuartetApprox.Prediction
@[expose] public section
namespace QuartetApprox

def outSignature (t : Tree Nat) : List Nat :=
  [[1,2,3].getD (rootTag t 1 2 3).val 4,
   [0,2,3].getD (rootTag t 0 2 3).val 4,
   [0,1,3].getD (rootTag t 0 1 3).val 4,
   [0,1,2].getD (rootTag t 0 1 2).val 4]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Kernel-checked enumeration of the two shapes and their named leaf orders. -/
theorem fourShape_pattern (balanced : Bool) (a b c d : Fin 4)
    (proper : [a.val,b.val,c.val,d.val].Nodup) :
    ∃ i : Fin 15,
      (quartetTag (fourShape balanced a.val b.val c.val d.val) 0 1 2 3).val=split i ∧
      outSignature (fourShape balanced a.val b.val c.val d.val)=outTable[i.val]! := by
  decide +revert

theorem four_tree_pattern (t : Tree Nat) (valid : onLabels 4 t) :
    ∃ i : Fin 15, (quartetTag t 0 1 2 3).val=split i ∧ outSignature t=outTable[i.val]! := by
  have hlen : (labels t).length=4 := by simpa using valid.length_eq
  obtain ⟨balanced,a,b,c,d,hperm,hs⟩ := four_leaf_shape t hlen
  have hproper : [a,b,c,d].Nodup := hperm.nodup (nodup_onLabels 4 t valid)
  have ha : a<4 := List.mem_range.mp (valid.mem_iff.mp (hperm.mem_iff.mpr (by simp)))
  have hb : b<4 := List.mem_range.mp (valid.mem_iff.mp (hperm.mem_iff.mpr (by simp)))
  have hc : c<4 := List.mem_range.mp (valid.mem_iff.mp (hperm.mem_iff.mpr (by simp)))
  have hd : d<4 := List.mem_range.mp (valid.mem_iff.mp (hperm.mem_iff.mpr (by simp)))
  obtain ⟨i,hi,hout⟩ := fourShape_pattern balanced ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ hproper
  have hroot (x y z : Nat) : rootTag t x y z=rootTag (fourShape balanced a b c d) x y z :=
    rootTag_congr_summaries _ _ x y z (hs _)
  refine ⟨i,?_,?_⟩
  · simpa only [quartetTag,hroot] using hi
  · simpa only [outSignature,hroot] using hout

theorem rootTag_of_summary_eq (t u : Tree Nat) (a b c d e f : Nat)
    (h : summarize (queryColor (Request.mk a b c 0)) t=
      summarize (queryColor (Request.mk d e f 0)) u) : rootTag t a b c=rootTag u d e f := by
  have hleft : (fun y : Nat => if y=a then Fragment.one 0 else if y=b then Fragment.one 1
      else if y=c then Fragment.one 2 else Fragment.empty)=queryColor (Request.mk a b c 0) := by
    funext y; rfl
  have hright : (fun y : Nat => if y=d then Fragment.one 0 else if y=e then Fragment.one 1
      else if y=f then Fragment.one 2 else Fragment.empty)=queryColor (Request.mk d e f 0) := by
    funext y; rfl
  unfold rootTag
  rw [hleft,hright,h]

theorem rootTag_relabel (g : Nat → Nat) (t : Tree Nat) (a b c : Nat)
    (faithful : ∀ y∈labels t, ∀ z∈[a,b,c], g y=g z ↔ y=z) :
    rootTag (substitute (fun y => .tip (g y)) t) (g a) (g b) (g c)=rootTag t a b c := by
  apply rootTag_of_summary_eq
  rw [substitution]
  apply summarize_congr_on_labels
  intro y hy
  simp only [Function.comp_apply,summarize,queryColor]
  simp only [faithful y hy a (by simp),faithful y hy b (by simp),faithful y hy c (by simp)]

def encodeFour (a b c : Nat) (y : Nat) : Nat :=
  if y=a then 0 else if y=b then 1 else if y=c then 2 else 3

theorem encodeFour_faithful (a b c d : Nat) (proper : [a,b,c,d].Nodup)
    (x : Nat) (hx : x∈[a,b,c,d]) (y : Nat) (hy : y∈[a,b,c,d]) :
    encodeFour a b c x=encodeFour a b c y ↔ x=y := by
  have hn := List.pairwise_cons.mp proper
  have hab : a≠b := by simpa using hn.1 b (by simp)
  have hac : a≠c := by simpa using hn.1 c (by simp)
  have had : a≠d := by simpa using hn.1 d (by simp)
  have hbc : b≠c := by simpa using (List.pairwise_cons.mp hn.2).1 c (by simp)
  have hbd : b≠d := by simpa using (List.pairwise_cons.mp hn.2).1 d (by simp)
  have hcd : c≠d := by simpa using (List.pairwise_cons.mp (List.pairwise_cons.mp hn.2).2).1 d (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp_all [encodeFour,Ne.symm hab,Ne.symm hac,Ne.symm had,Ne.symm hbc,Ne.symm hbd,Ne.symm hcd]

theorem quartet_witness_four (t u : Tree Nat) (ht : onLabels 4 t) (hu : onLabels 4 u)
    (different : quartetTag t 0 1 2 3≠quartetTag u 0 1 2 3) :
    rootTag t 1 2 3≠rootTag u 1 2 3 ∨ rootTag t 0 2 3≠rootTag u 0 2 3 ∨
      rootTag t 0 1 3≠rootTag u 0 1 3 ∨ rootTag t 0 1 2≠rootTag u 0 1 2 := by
  obtain ⟨i,hi,houtt⟩ := four_tree_pattern t ht
  obtain ⟨j,hj,houtu⟩ := four_tree_pattern u hu
  have hsplit : split i≠split j := by
    intro h
    apply different
    exact Fin.ext (hi.trans (h.trans hj.symm))
  obtain ⟨k,hk⟩ := quartet_witness i j hsplit
  by_contra h
  push Not at h
  have hs : outSignature t=outSignature u := by simp only [outSignature,h.1,h.2.1,h.2.2.1,h.2.2.2]
  apply hk
  simp only [omitted]
  rw [← houtt,← houtu,hs]

theorem quartetTag_congr_rootTags (t u : Tree Nat) (a b c d w x y z : Nat)
    (ht : ∀ i∈[a,b,c,d], ∀ j∈[a,b,c,d], ∀ k∈[a,b,c,d],
      rootTag t i j k=rootTag u
        (if i=a then w else if i=b then x else if i=c then y else z)
        (if j=a then w else if j=b then x else if j=c then y else z)
        (if k=a then w else if k=b then x else if k=c then y else z))
    (proper : [a,b,c,d].Nodup) : quartetTag t a b c d=quartetTag u w x y z := by
  have hn := List.pairwise_cons.mp proper
  have hab : a≠b := by simpa using hn.1 b (by simp)
  have hac : a≠c := by simpa using hn.1 c (by simp)
  have had : a≠d := by simpa using hn.1 d (by simp)
  have hbc : b≠c := by simpa using (List.pairwise_cons.mp hn.2).1 c (by simp)
  have hbd : b≠d := by simpa using (List.pairwise_cons.mp hn.2).1 d (by simp)
  have hcd : c≠d := by simpa using (List.pairwise_cons.mp (List.pairwise_cons.mp hn.2).2).1 d (by simp)
  simp only [quartetTag]
  simp only [ht a (by simp) b (by simp) c (by simp),ht a (by simp) b (by simp) d (by simp),
    ht c (by simp) d (by simp) a (by simp),ht c (by simp) d (by simp) b (by simp),
    ht a (by simp) c (by simp) b (by simp),ht a (by simp) c (by simp) d (by simp),
    ht b (by simp) d (by simp) a (by simp),ht b (by simp) d (by simp) c (by simp),
    hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm had,
    Ne.symm hbc,Ne.symm hbd,Ne.symm hcd,ite_true,ite_false]

theorem encodeFour_values (a b c d : Nat) (proper : [a,b,c,d].Nodup) :
    encodeFour a b c a=0 ∧ encodeFour a b c b=1 ∧
      encodeFour a b c c=2 ∧ encodeFour a b c d=3 := by
  have hba : b≠a := by intro h; subst b; simp at proper
  have hca : c≠a := by intro h; subst c; simp at proper
  have hcb : c≠b := by intro h; subst c; simp at proper
  have hda : d≠a := by intro h; subst d; simp at proper
  have hdb : d≠b := by intro h; subst d; simp at proper
  have hdc : d≠c := by intro h; subst d; simp at proper
  simp [encodeFour,hba,hca,hcb,hda,hdb,hdc]

/-- The finite quartet table applies to every actual four-leaf restriction. -/
theorem quartet_witness_named (t u : Tree Nat) (a b c d : Nat)
    (proper : [a,b,c,d].Nodup)
    (ht : (labels t).Perm [a,b,c,d]) (hu : (labels u).Perm [a,b,c,d])
    (different : quartetTag t a b c d≠quartetTag u a b c d) :
    rootTag t b c d≠rootTag u b c d ∨ rootTag t a c d≠rootTag u a c d ∨
      rootTag t a b d≠rootTag u a b d ∨ rootTag t a b c≠rootTag u a b c := by
  let g := encodeFour a b c
  let relabel (v : Tree Nat) := substitute (fun x => .tip (g x)) v
  obtain ⟨hga,hgb,hgc,hgd⟩ := encodeFour_values a b c d proper
  have mapped_valid (v : Tree Nat) (hv : (labels v).Perm [a,b,c,d]) : onLabels 4 (relabel v) := by
    have hm := hv.map g
    simpa [onLabels,relabel,labels_substitute,labels,← List.map_eq_flatMap,g,hga,hgb,hgc,hgd,List.range_succ] using hm
  have hroot (v : Tree Nat) (hv : (labels v).Perm [a,b,c,d])
      (x : Nat) (hx : x∈[a,b,c,d]) (y : Nat) (hy : y∈[a,b,c,d])
      (z : Nat) (hz : z∈[a,b,c,d]) :
      rootTag (relabel v) (g x) (g y) (g z)=rootTag v x y z := by
    apply rootTag_relabel
    intro w hw k hk
    apply encodeFour_faithful a b c d proper w (hv.mem_iff.mp hw) k
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hx
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hy
    exact (List.mem_singleton.mp hk) ▸ hz
  have hquart (v : Tree Nat) (hv : (labels v).Perm [a,b,c,d]) :
      quartetTag v a b c d=quartetTag (relabel v) 0 1 2 3 := by
    apply quartetTag_congr_rootTags _ _ _ _ _ _ _ _ _ _ _ proper
    intro x hx y hy z hz
    exact (hroot v hv x hx y hy z hz).symm
  have hdiff : quartetTag (relabel t) 0 1 2 3≠quartetTag (relabel u) 0 1 2 3 := by
    simpa only [← hquart t ht,← hquart u hu] using different
  have h := quartet_witness_four (relabel t) (relabel u) (mapped_valid t ht) (mapped_valid u hu) hdiff
  have h1 (v : Tree Nat) (hv : (labels v).Perm [a,b,c,d]) :
      rootTag (relabel v) 1 2 3=rootTag v b c d := by
    simpa only [g,hgb,hgc,hgd] using hroot v hv b (by simp) c (by simp) d (by simp)
  have h2 (v : Tree Nat) (hv : (labels v).Perm [a,b,c,d]) :
      rootTag (relabel v) 0 2 3=rootTag v a c d := by
    simpa only [g,hga,hgc,hgd] using hroot v hv a (by simp) c (by simp) d (by simp)
  have h3 (v : Tree Nat) (hv : (labels v).Perm [a,b,c,d]) :
      rootTag (relabel v) 0 1 3=rootTag v a b d := by
    simpa only [g,hga,hgb,hgd] using hroot v hv a (by simp) b (by simp) d (by simp)
  have h4 (v : Tree Nat) (hv : (labels v).Perm [a,b,c,d]) :
      rootTag (relabel v) 0 1 2=rootTag v a b c := by
    simpa only [g,hga,hgb,hgc] using hroot v hv a (by simp) b (by simp) c (by simp)
  simpa only [h1 t ht,h1 u hu,h2 t ht,h2 u hu,h3 t ht,h3 u hu,h4 t ht,h4 u hu] using h

theorem rootTag_encodeFour (a b c d : Nat) (proper : [a,b,c,d].Nodup)
    (v : Tree Nat) (subset : ∀ x∈labels v, x∈[a,b,c,d])
    (x : Nat) (hx : x∈[a,b,c,d]) (y : Nat) (hy : y∈[a,b,c,d])
    (z : Nat) (hz : z∈[a,b,c,d]) :
    rootTag (substitute (fun i => .tip (encodeFour a b c i)) v)
      (encodeFour a b c x) (encodeFour a b c y) (encodeFour a b c z)=rootTag v x y z := by
  apply rootTag_relabel
  intro w hw k hk
  apply encodeFour_faithful a b c d proper w (subset w hw) k
  rcases List.mem_cons.mp hk with rfl | hk
  · exact hx
  rcases List.mem_cons.mp hk with rfl | hk
  · exact hy
  exact (List.mem_singleton.mp hk) ▸ hz

theorem quartetTag_encodeFour (a b c d : Nat) (proper : [a,b,c,d].Nodup)
    (v : Tree Nat) (subset : ∀ x∈labels v, x∈[a,b,c,d]) :
    quartetTag v a b c d=
      quartetTag (substitute (fun i => .tip (encodeFour a b c i)) v) 0 1 2 3 := by
  apply quartetTag_congr_rootTags _ _ _ _ _ _ _ _ _ _ _ proper
  intro x hx y hy z hz
  exact (rootTag_encodeFour a b c d proper v subset x hx y hy z hz).symm

theorem encoded_four_valid (a b c d : Nat) (proper : [a,b,c,d].Nodup)
    (v : Tree Nat) (hv : (labels v).Perm [a,b,c,d]) :
    onLabels 4 (substitute (fun i => .tip (encodeFour a b c i)) v) := by
  obtain ⟨hga,hgb,hgc,hgd⟩ := encodeFour_values a b c d proper
  have hm := hv.map (encodeFour a b c)
  simpa [onLabels,labels_substitute,labels,← List.map_eq_flatMap,hga,hgb,hgc,hgd,List.range_succ] using hm

end QuartetApprox
