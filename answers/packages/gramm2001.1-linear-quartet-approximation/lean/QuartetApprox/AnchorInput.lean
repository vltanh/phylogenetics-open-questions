module
public import QuartetApprox.Rerooting
public import QuartetApprox.Errors
@[expose] public section
namespace QuartetApprox

def tripletStar (tri : List Nat) (i : Fin 3) : Tree Nat :=
  match tri with
  | [a,b,c] => if i=0 then threeShape a b c
    else if i=1 then threeShape b a c else threeShape c a b
  | _ => .tip 0

theorem pieces_length_le {α} (t : Tree α) (f : α → Fragment) :
    (pieces f t).length≤(labels t).length := by
  rw [pieces_labels]
  exact List.length_filterMap_le _ _

theorem pair_summary_perm (a b c d : Nat) (hp : [a,b].Perm [c,d]) (f : Nat → Fragment) :
    combine (f a) (f b)=combine (f c) (f d) := by
  apply local_summary_invariant (.fork (.tip a) (.tip b)) (.fork (.tip c) (.tip d)) f hp
  simpa [labels] using pieces_length_le (.fork (.tip a) (.tip b)) f

theorem tripletStar_tag (a b c : Nat) (proper : [a,b,c].Nodup) (i : Fin 3) :
    tag (tripletStar [a,b,c] i) [a,b,c]=i := by
  have hab : a≠b := by intro h; subst a; simp at proper
  have hac : a≠c := by intro h; subst a; simp at proper
  have hbc : b≠c := by intro h; subst b; simp at proper
  fin_cases i <;> simp [tripletStar,threeShape,tag,rootTag,summarize,combine,
    Ne.symm hab,Ne.symm hac,Ne.symm hbc]

/-- The rooted tag determines the exact three-leaf shape up to child order. -/
theorem three_leaf_star (t : Tree Nat) (a b c : Nat) (proper : [a,b,c].Nodup)
    (valid : (labels t).Perm [a,b,c]) :
    ∃ i : Fin 3, tag t [a,b,c]=i ∧
      ∀ f : Nat → Fragment, summarize f t=summarize f (tripletStar [a,b,c] i) := by
  have hlen : (labels t).length=3 := by simpa using valid.length_eq
  obtain ⟨x,y,z,hp,hs⟩ := three_leaf_shape t hlen
  have hperm : [x,y,z].Perm [a,b,c] := hp.symm.trans valid
  have hx : x∈[a,b,c] := hperm.mem_iff.mp (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  have shape (i : Fin 3) (hshape : ∀ f, summarize f t=summarize f (tripletStar [a,b,c] i)) :
      tag t [a,b,c]=i := by
    apply Eq.trans _ (tripletStar_tag a b c proper i)
    exact rootTag_congr_summaries _ _ a b c (hshape _)
  rcases hx with hxa | hxb | hxc
  · subst x
    have htail : [y,z].Perm [b,c] := hperm.cons_inv
    have hshape : ∀ f, summarize f t=summarize f (tripletStar [a,b,c] 0) := by
      intro f
      rw [hs f]
      simpa only [tripletStar,threeShape,summarize,ite_true] using
        congrArg (combine (f a)) (pair_summary_perm y z b c htail f)
    exact ⟨0,shape 0 hshape,hshape⟩
  · subst x
    have htail : [y,z].Perm [a,c] :=
      (hperm.trans (List.Perm.swap a b [c]).symm).cons_inv
    have hshape : ∀ f, summarize f t=summarize f (tripletStar [a,b,c] 1) := by
      intro f
      rw [hs f]
      simpa [tripletStar,threeShape,summarize] using
        congrArg (combine (f b)) (pair_summary_perm y z a c htail f)
    exact ⟨1,shape 1 hshape,hshape⟩
  · subst x
    have hmove : [a,b,c].Perm [c,a,b] :=
      (List.perm_append_comm : ([a,b]++[c]).Perm ([c]++[a,b]))
    have htail : [y,z].Perm [a,b] := (hperm.trans hmove).cons_inv
    have hshape : ∀ f, summarize f t=summarize f (tripletStar [a,b,c] 2) := by
      intro f
      rw [hs f]
      simpa [tripletStar,threeShape,summarize] using
        congrArg (combine (f c)) (pair_summary_perm y z a b htail f)
    exact ⟨2,shape 2 hshape,hshape⟩

def quartetAnchorMap (quad : List Nat) (a : Nat) (i : Fin 3) : Fin 3 :=
  tag (.fork (.tip a) (tripletStar (quad.erase a) i)) quad

def anchorPermutation (position : Fin 4) (i : Fin 3) : Fin 3 :=
  if position=0 then i
  else if position=1 then if i=0 then 0 else if i=1 then 2 else 1
  else if position=2 then if i=0 then 1 else if i=1 then 2 else 0
  else if i=0 then 2 else if i=1 then 1 else 0

theorem anchorPermutation_bijective (position : Fin 4) :
    Function.Bijective (anchorPermutation position) := by
  decide +revert

theorem named_anchor_maps (a b c d : Nat) (proper : [a,b,c,d].Nodup) (i : Fin 3) :
    quartetAnchorMap [a,b,c,d] a i=anchorPermutation 0 i ∧
    quartetAnchorMap [a,b,c,d] b i=anchorPermutation 1 i ∧
    quartetAnchorMap [a,b,c,d] c i=anchorPermutation 2 i ∧
    quartetAnchorMap [a,b,c,d] d i=anchorPermutation 3 i := by
  have hab : a≠b := by intro h; subst a; simp at proper
  have hac : a≠c := by intro h; subst a; simp at proper
  have had : a≠d := by intro h; subst a; simp at proper
  have hbc : b≠c := by intro h; subst b; simp at proper
  have hbd : b≠d := by intro h; subst b; simp at proper
  have hcd : c≠d := by intro h; subst c; simp at proper
  fin_cases i <;>
    simp [quartetAnchorMap,anchorPermutation,tripletStar,threeShape,tag,quartetTag,rootTag,
      summarize,combine,hab,hac,had,hbc,hbd,hcd,
      Ne.symm hab,Ne.symm hac,Ne.symm had,Ne.symm hbc,Ne.symm hbd,Ne.symm hcd]

theorem quartetAnchorMap_bijective (quad : List Nat) (length : quad.length=4)
    (proper : quad.Nodup) (a : Nat) (ha : a∈quad) : Function.Bijective (quartetAnchorMap quad a) := by
  obtain ⟨b,c,d,e,rfl⟩ := List.length_eq_four.mp length
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with hab | hac | had | hae
  · subst a
    have hfun : quartetAnchorMap [b,c,d,e] b=anchorPermutation 0 :=
      funext (fun i => (named_anchor_maps b c d e proper i).1)
    rw [hfun]
    exact anchorPermutation_bijective 0
  · subst a
    have hfun : quartetAnchorMap [b,c,d,e] c=anchorPermutation 1 :=
      funext (fun i => (named_anchor_maps b c d e proper i).2.1)
    rw [hfun]
    exact anchorPermutation_bijective 1
  · subst a
    have hfun : quartetAnchorMap [b,c,d,e] d=anchorPermutation 2 :=
      funext (fun i => (named_anchor_maps b c d e proper i).2.2.1)
    rw [hfun]
    exact anchorPermutation_bijective 2
  · subst a
    have hfun : quartetAnchorMap [b,c,d,e] e=anchorPermutation 3 :=
      funext (fun i => (named_anchor_maps b c d e proper i).2.2.2)
    rw [hfun]
    exact anchorPermutation_bijective 3

def decodeAnchor (quad : List Nat) (a : Nat) (value : Fin 3) : Fin 3 :=
  ((List.finRange 3).find? (fun i => quartetAnchorMap quad a i == value)).getD 0

theorem decodeAnchor_map (quad : List Nat) (length : quad.length=4)
    (proper : quad.Nodup) (a : Nat) (ha : a∈quad) (i : Fin 3) :
    decodeAnchor quad a (quartetAnchorMap quad a i)=i := by
  unfold decodeAnchor
  cases hfind : (List.finRange 3).find? (fun j => quartetAnchorMap quad a j == quartetAnchorMap quad a i) with
  | none =>
    have h := List.find?_eq_none.mp hfind i (List.mem_finRange i)
    simp at h
  | some j =>
    simp only [Option.getD_some]
    apply (quartetAnchorMap_bijective quad length proper a ha).1
    have hj : (quartetAnchorMap quad a j == quartetAnchorMap quad a i)=true :=
      List.find?_some (p := fun k => quartetAnchorMap quad a k == quartetAnchorMap quad a i) hfind
    exact beq_iff_eq.mp hj

theorem quartetAnchorMap_decode (quad : List Nat) (length : quad.length=4)
    (proper : quad.Nodup) (a : Nat) (ha : a∈quad) (value : Fin 3) :
    quartetAnchorMap quad a (decodeAnchor quad a value)=value := by
  obtain ⟨i,rfl⟩ := (quartetAnchorMap_bijective quad length proper a ha).2 value
  rw [decodeAnchor_map quad length proper a ha i]

theorem anchored_three_tag_map (quad : List Nat) (length : quad.length=4)
    (proper : quad.Nodup) (a : Nat) (ha : a∈quad) (T : Tree Nat)
    (valid : (labels T).Perm (quad.erase a)) :
    tag (.fork (.tip a) T) quad=quartetAnchorMap quad a (tag T (quad.erase a)) := by
  have hlen : (quad.erase a).length=3 := by rw [List.length_erase_of_mem ha,length]
  obtain ⟨b,c,d,htri⟩ := List.length_eq_three.mp hlen
  have hproper : [b,c,d].Nodup := htri ▸ proper.erase a
  obtain ⟨i,htag,hsummary⟩ := three_leaf_star T b c d hproper (htri ▸ valid)
  unfold quartetAnchorMap
  rw [htri,htag]
  apply quartet_query_summary_congr _ _ _ quad length
  intro f
  simp only [summarize]
  rw [hsummary f]

/-- Restricting the rooted subtree gives exactly the decoded anchor relation. -/
theorem anchored_query_map (n a : Nat) (T : Tree Nat)
    (valid : onLabels n (.fork (.tip a) T)) (quad : List Nat)
    (hquad : quad∈choose 4 (List.range n)) (ha : a∈quad) :
    tag (.fork (.tip a) T) quad=quartetAnchorMap quad a (tag T (quad.erase a)) := by
  have hs := (mem_choose 4 _ _).mp hquad
  have proper : quad.Nodup := List.nodup_range.sublist hs.1
  have hlen : (quad.erase a).length=3 := by rw [List.length_erase_of_mem ha,hs.2]
  obtain ⟨b,c,d,htri⟩ := List.length_eq_three.mp hlen
  have hnd := nodup_onLabels n (.fork (.tip a) T) valid
  have notT : a∉labels T := (List.nodup_cons.mp hnd).1
  have inT (x : Nat) (hx : x∈quad.erase a) : x∈labels T := by
    have hmem := proper.mem_erase_iff.mp hx
    have hlabels := valid.mem_iff.mpr (hs.1.subset hmem.2)
    exact (List.mem_cons.mp hlabels).resolve_left hmem.1
  let Q := quad.toFinset
  have hb : b∈quad.erase a := by rw [htri]; simp
  have hfilter : (labels T).filter (fun x => decide (x∈Q))≠[] := by
    intro hempty
    have hbin : b∈(labels T).filter (fun x => decide (x∈Q)) := by
      simp only [List.mem_filter,decide_eq_true_eq]
      exact ⟨inT b hb,List.mem_toFinset.mpr (proper.mem_erase_iff.mp hb).2⟩
    simp [hempty] at hbin
  obtain ⟨U,hU⟩ := prune_exists (fun x => decide (x∈Q)) T hfilter
  have hperm : (labels U).Perm (quad.erase a) := by
    apply (List.perm_ext_iff_of_nodup (prune_nodup _ T U (List.nodup_cons.mp hnd).2 hU) (proper.erase a)).mpr
    intro x
    rw [labels_of_prune _ T U hU]
    simp only [List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨hxT,hxQ⟩
      apply proper.mem_erase_iff.mpr
      exact ⟨fun h => notT (h ▸ hxT),List.mem_toFinset.mp hxQ⟩
    · intro hx
      exact ⟨inT x hx,List.mem_toFinset.mpr (proper.mem_erase_iff.mp hx).2⟩
  have hp : prune (fun x => decide (x∈Q)) (.fork (.tip a) T)=some (.fork (.tip a) U) := by
    have haQ : decide (a∈Q)=true := by simpa [Q] using ha
    simp only [prune,haQ,ite_true,hU]
  have htag : tag (.fork (.tip a) U) quad=tag (.fork (.tip a) T) quad := by
    obtain ⟨w,x,y,z,hq⟩ := List.length_eq_four.mp hs.2
    rw [hq]
    apply quartetTag_prune Q _ _ hp w x y z <;> simp [Q,hq]
  have hroot : tag U (quad.erase a)=tag T (quad.erase a) := by
    rw [htri]
    apply rootTag_prune Q T U hU b c d
    · exact List.mem_toFinset.mpr (proper.mem_erase_iff.mp hb).2
    · exact List.mem_toFinset.mpr (proper.mem_erase_iff.mp (by rw [htri]; simp : c∈quad.erase a)).2
    · exact List.mem_toFinset.mpr (proper.mem_erase_iff.mp (by rw [htri]; simp : d∈quad.erase a)).2
  rw [← htag,anchored_three_tag_map quad hs.2 proper a ha U hperm,hroot]

theorem anchored_decode_error (n a : Nat) (T : Tree Nat) (data : Profile)
    (valid : onLabels n (.fork (.tip a) T)) (quad : List Nat)
    (hquad : quad∈choose 4 (List.range n)) (ha : a∈quad) :
    tag T (quad.erase a)≠decodeAnchor quad a (data quad) ↔
      tag (.fork (.tip a) T) quad≠data quad := by
  have hs := (mem_choose 4 _ _).mp hquad
  have proper : quad.Nodup := List.nodup_range.sublist hs.1
  rw [anchored_query_map n a T valid quad hquad ha]
  have hmap := (quartetAnchorMap_bijective quad hs.2 proper a ha).1
  have hdecode := quartetAnchorMap_decode quad hs.2 proper a ha (data quad)
  constructor
  · intro hneq heq
    apply hneq
    exact hmap (heq.trans hdecode.symm)
  · intro hneq heq
    exact hneq (by rw [heq,hdecode])

end QuartetApprox
