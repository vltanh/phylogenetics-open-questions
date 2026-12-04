module
public import TrinetBlocks.Decode

public noncomputable section
namespace TrinetBlocks

mutual

theorem trace_all (S : Finset Nat) (d : Tree) (hd : legal false d)
    (hs : ∀ x ∈ leaves d, x ∈ S) : trace S d = d := by
  cases d with
  | empty => rfl
  | tip x => simp [trace, hs x (by simp [leaves])]
  | fork a b =>
    obtain ⟨hna,hnb,ha,hb⟩ := hd
    rw [trace, trace_all S a ha (fun x hx => hs x (by simp [leaves,hx])),
      trace_all S b hb (fun x hx => hs x (by simp [leaves,hx]))]
    simp [smartFork,hna,hnb]
  | gall b l r =>
    obtain ⟨_,hn,hb,hl,hr⟩ := hd
    rw [trace, trace_all S b hb (fun x hx => hs x (by simp [leaves,hx])),
      trace_allF S l hl (fun x hx => hs x (by simp [leaves,hx])),
      trace_allF S r hr (fun x hx => hs x (by simp [leaves,hx]))]
    exact smartGall_keep b l r hn

theorem trace_allF (S : Finset Nat) (f : Forest) (hf : forestLegal false f)
    (hs : ∀ x ∈ forestLeaves f, x ∈ S) : traceF S f = f := by
  cases f with
  | nil => rfl
  | cons a rest =>
    obtain ⟨hne,ha,hr⟩ := hf
    rw [traceF, trace_all S a ha (fun x hx => hs x (by simp [forestLeaves,hx])),
      trace_allF S rest hr (fun x hx => hs x (by simp [forestLeaves,hx]))]
    simp [prepend,hne]

end

theorem trace_state_self {X S : Finset Nat} {d : Tree} (hd : State X d) (h : X ⊆ S) :
    trace S d = d := by
  apply trace_all _ _ hd.1
  intro x hx
  apply h
  rw [← hd.2.2, taxa]
  exact List.mem_toFinset.mpr hx

mutual

theorem trace_none (S : Finset Nat) (d : Tree)
    (hs : ∀ x ∈ leaves d, x ∉ S) : trace S d = .empty := by
  cases d with
  | empty => rfl
  | tip x => simp [trace, hs x (by simp [leaves])]
  | fork a b =>
    rw [trace, trace_none S a (fun x hx => hs x (by simp [leaves,hx])),
      trace_none S b (fun x hx => hs x (by simp [leaves,hx]))]
    rfl
  | gall b l r =>
    rw [trace, trace_none S b (fun x hx => hs x (by simp [leaves,hx])),
      trace_noneF S l (fun x hx => hs x (by simp [leaves,hx])),
      trace_noneF S r (fun x hx => hs x (by simp [leaves,hx]))]
    rfl

theorem trace_noneF (S : Finset Nat) (f : Forest)
    (hs : ∀ x ∈ forestLeaves f, x ∉ S) : traceF S f = .nil := by
  cases f with
  | nil => rfl
  | cons a rest =>
    rw [traceF, trace_none S a (fun x hx => hs x (by simp [forestLeaves,hx])),
      trace_noneF S rest (fun x hx => hs x (by simp [forestLeaves,hx]))]
    rfl

end

theorem state_smartFork {X Y : Finset Nat} {a b : Tree} (ha : State X a) (hb : State Y b)
    (hxy : Disjoint X Y) : State (X ∪ Y) (smartFork a b) := by
  refine ⟨legal_smartFork _ ha.1 hb.1, ?_, ?_⟩
  · rw [leaves_smartFork, List.nodup_append]
    refine ⟨ha.2.1, hb.2.1, fun x hx y hy h => ?_⟩
    subst y
    have hxa : x ∈ X := by
      rw [← ha.2.2, taxa]
      exact List.mem_toFinset.mpr hx
    have hxb : x ∈ Y := by
      rw [← hb.2.2, taxa]
      exact List.mem_toFinset.mpr hy
    exact Finset.disjoint_left.mp hxy hxa hxb
  · unfold taxa
    rw [leaves_smartFork, List.toFinset_append]
    change taxa a ∪ taxa b = X ∪ Y
    rw [ha.2.2, hb.2.2]

theorem state_nonempty (X : Finset Nat) : ∃ d, State X d := by
  induction X using Finset.induction_on with
  | empty => exact ⟨.empty, by simp [State, legal, leaves, taxa]⟩
  | @insert x X hx ih =>
    obtain ⟨t, ht⟩ := ih
    have hx' : State {x} (.tip x) := by simp [State, legal, leaves, taxa]
    exact ⟨smartFork (.tip x) t, by
      simpa using state_smartFork hx' ht (by simpa using hx)⟩

theorem extend_state {X Y : Finset Nat} {p : Tree} (hp : State X p) (hxy : X ⊆ Y) :
    ∃ q, State Y q ∧ trace X q = p := by
  obtain ⟨extra,he⟩ := state_nonempty (Y \ X)
  refine ⟨smartFork p extra, ?_, ?_⟩
  · have h := state_smartFork hp he (Finset.disjoint_sdiff)
    rwa [Finset.union_sdiff_of_subset hxy] at h
  · rw [trace_smartFork, trace_state_self hp le_rfl]
    have he0 : trace X extra = .empty := by
      apply trace_none
      intro x hx
      have hx' : x ∈ Y \ X := by
        rw [← he.2.2, taxa]
        exact List.mem_toFinset.mpr hx
      exact (Finset.mem_sdiff.mp hx').2
    rw [he0]
    by_cases h : p = .empty <;> simp [smartFork,h]

theorem score_trace (cs : List Constraint) (S : Finset Nat) (d : Tree)
    (h : ∀ c ∈ cs, c.scope ⊆ S) : score cs (decode (trace S d)) = score cs (decode d) := by
  unfold score
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  have hres :
      restrictOrd c.scope (decode (trace S d)) = restrictOrd c.scope (decode d) := by
    rw [← decode_trace_tree, trace_comp, Finset.inter_eq_right.mpr (h c hc), decode_trace_tree]
  simp [reward,hres]


private theorem score_append (a b : List Constraint) (n : Tree) :
    score (a ++ b) n = score a n + score b n := by
  simp [score]

theorem score_le_total (cs : List Constraint) (n : Tree) :
    score cs n ≤ (cs.map Constraint.weight).sum := by
  induction cs with
  | nil => simp [score]
  | cons c cs ih =>
    change reward c n + score cs n ≤ c.weight + (cs.map Constraint.weight).sum
    have hc : reward c n ≤ c.weight := by
      unfold reward
      split <;> omega
    exact Nat.add_le_add hc ih

private def childScores (t : Bags) (p : Tree) : Set Nat :=
  {v | ∃ q, State (rootBag t) q ∧
    trace (taxa p ∩ rootBag t) q = trace (taxa p ∩ rootBag t) p ∧ v = value t q}

mutual

private theorem value_bound (t : Bags) (p : Tree) :
    value t p ≤ ((allConstraints t).map Constraint.weight).sum := by
  cases t with
  | node _ cs f =>
    rw [value, allConstraints, List.map_append, List.sum_append]
    exact Nat.add_le_add (score_le_total _ _) (valueF_bound f p)

private theorem valueF_bound (f : Branches) (p : Tree) :
    valueF f p ≤ ((allConstraintsF f).map Constraint.weight).sum := by
  cases f with
  | nil => rfl
  | cons t f =>
    rw [allConstraintsF, List.map_append, List.sum_append]
    change sSup (childScores t p) + valueF f p ≤ _
    apply Nat.add_le_add _ (valueF_bound f p)
    apply csSup_le'
    rintro _ ⟨q, _, _, rfl⟩
    exact value_bound t q

end

private theorem childScores_bdd (t : Bags) (p : Tree) : BddAbove (childScores t p) := by
  refine ⟨((allConstraints t).map Constraint.weight).sum, ?_⟩
  rintro _ ⟨q, _, _, rfl⟩
  exact value_bound t q

private theorem childScores_nonempty {P : Finset Nat} {t : Bags} {p : Tree}
    (hp : State P p) : (childScores t p).Nonempty := by
  let S := P ∩ rootBag t
  have hs : State S (trace S p) := by
    have h := trace_state hp S
    simpa [S, Finset.inter_assoc] using h
  obtain ⟨q,hq,htr⟩ := extend_state hs Finset.inter_subset_right
  refine ⟨value t q, q, hq, ?_, rfl⟩
  simpa [hp.2.2, S] using htr

mutual

private theorem all_scopes_in (t : Bags) (ht : Valid t) (c : Constraint)
    (hc : c ∈ allConstraints t) : c.scope ⊆ allTaxa t := by
  cases t with
  | node b cs f =>
    obtain ⟨hl,hf⟩ := ht
    rw [allConstraints, List.mem_append] at hc
    rcases hc with h | h
    · exact (hl c h).2.1.trans Finset.subset_union_left
    · exact (scopes_below f hf c h).trans Finset.subset_union_right

private theorem scopes_below (f : Branches) {parent seen : Finset Nat}
    (hf : ValidChildren parent seen f) (c : Constraint) (hc : c ∈ allConstraintsF f) :
    c.scope ⊆ allTaxaF f := by
  cases f with
  | nil => simp [allConstraintsF] at hc
  | cons t f =>
    obtain ⟨ht,_,hf'⟩ := hf
    rw [allConstraintsF, List.mem_append] at hc
    rcases hc with h | h
    · exact (all_scopes_in t ht c h).trans Finset.subset_union_left
    · exact (scopes_below f hf' c h).trans Finset.subset_union_right

end

private theorem root_subset (t : Bags) : rootBag t ⊆ allTaxa t := by
  cases t
  exact Finset.subset_union_left

private theorem trace_eq_of_traces {d e : Tree} {S U : Finset Nat}
    (he : trace U d = e) (h : S ⊆ U) : trace S d = trace S e := by
  rw [← he, trace_comp, Finset.inter_eq_right.mpr h]

private theorem trace_substate {X S : Finset Nat} {d : Tree} (hd : State X d)
    (hs : S ⊆ X) : State S (trace S d) := by
  simpa [Finset.inter_eq_right.mpr hs] using trace_state hd S


mutual

private theorem bag_upper (t : Bags) (ht : Valid t) {p d : Tree}
    (hp : State (rootBag t) p) (hd : State (allTaxa t) d) (he : trace (rootBag t) d = p) :
    score (allConstraints t) (decode d) ≤ value t p := by
  cases t with
  | node b cs f =>
    obtain ⟨hl,hf⟩ := ht
    have hlocal := score_trace cs b d (fun c hc => (hl c hc).2.1)
    change trace b d = p at he
    rw [he] at hlocal
    rw [allConstraints, score_append, value, ← hlocal]
    exact Nat.add_le_add_left (forest_upper f hf hp le_rfl hd he) _

private theorem forest_upper (f : Branches) {base seen : Finset Nat}
    (hf : ValidChildren base seen f) {p d : Tree} (hp : State base p) (hsub : base ⊆ seen)
    (hd : State (seen ∪ allTaxaF f) d) (he : trace base d = p) :
    score (allConstraintsF f) (decode d) ≤ valueF f p := by
  cases f with
  | nil => simp [allConstraintsF, score, valueF]
  | cons t rest =>
    obtain ⟨ht,_,hr⟩ := hf
    let sub := trace (allTaxa t) d
    let q := trace (rootBag t) sub
    have hsubstate : State (allTaxa t) sub := trace_substate hd (by
      rw [allTaxaF]; exact Finset.subset_union_left.trans Finset.subset_union_right)
    have hq : State (rootBag t) q := trace_substate hsubstate (root_subset t)
    let S := base ∩ rootBag t
    have heS : trace S q = trace S p := by
      change trace S (trace (rootBag t) (trace (allTaxa t) d)) = _
      rw [trace_comp, Finset.inter_eq_right.mpr Finset.inter_subset_right,
        trace_comp, Finset.inter_eq_right.mpr (Finset.inter_subset_right.trans (root_subset t))]
      exact trace_eq_of_traces he Finset.inter_subset_left
    have hval : value t q ≤ sSup (childScores t p) := by
      refine le_csSup (childScores_bdd t p) ⟨q,hq,?_ ,rfl⟩
      rw [hp.2.2]
      exact heS
    have hsc := score_trace (allConstraints t) (allTaxa t) d (all_scopes_in t ht)
    have hchild := bag_upper t ht hq hsubstate (rfl : trace (rootBag t) sub = q)
    rw [allConstraintsF, score_append]
    change _ ≤ sSup (childScores t p) + valueF rest p
    refine Nat.add_le_add ?_ (forest_upper rest hr hp (hsub.trans Finset.subset_union_left) ?_ he)
    · exact hsc.symm.le.trans (hchild.trans hval)
    · simpa [allTaxaF, Finset.union_assoc] using hd

end

mutual

private theorem bag_witness (glue : SeparatorExtension) (t : Bags) (ht : Valid t)
    {p : Tree} (hp : State (rootBag t) p) :
    ∃ d, State (allTaxa t) d ∧ trace (rootBag t) d = p ∧
      score (allConstraints t) (decode d) = value t p := by
  cases t with
  | node b cs f =>
    obtain ⟨hl,hf⟩ := ht
    obtain ⟨d,hd,he,hscore⟩ := forest_witness glue f hf hp le_rfl hp (trace_state_self hp le_rfl)
    have hlocal := score_trace cs b d (fun c hc => (hl c hc).2.1)
    rw [he] at hlocal
    refine ⟨d,hd,he,?_⟩
    rw [allConstraints, score_append, value, ← hlocal, hscore]

private theorem forest_witness (glue : SeparatorExtension)
    (f : Branches) {base seen : Finset Nat} (hf : ValidChildren base seen f)
    {p acc : Tree} (hp : State base p) (hsub : base ⊆ seen)
    (ha : State seen acc) (he : trace base acc = p) :
    ∃ d, State (seen ∪ allTaxaF f) d ∧ trace seen d = acc ∧
      score (allConstraintsF f) (decode d) = valueF f p := by
  cases f with
  | nil =>
    exact ⟨acc, by simpa [allTaxaF] using ha, trace_state_self ha le_rfl, by
      simp [allConstraintsF, score, valueF]⟩
  | cons t rest =>
    obtain ⟨ht,hsep,hr⟩ := hf
    obtain ⟨q,hq,htr,hmax⟩ := Nat.sSup_mem (childScores_nonempty (t := t) hp) (childScores_bdd t p)
    obtain ⟨d,hd,hdt,hscore⟩ := bag_witness glue t ht hq
    let S := base ∩ rootBag t
    have heq : seen ∩ allTaxa t = S := by
      apply Finset.Subset.antisymm
      · simpa [Finset.inter_comm (allTaxa t) seen, S] using hsep
      · exact Finset.inter_subset_inter hsub (root_subset t)
    have hmatch : trace (seen ∩ allTaxa t) acc = trace (seen ∩ allTaxa t) d := by
      rw [heq, trace_eq_of_traces he Finset.inter_subset_left,
        trace_eq_of_traces hdt Finset.inter_subset_right]
      simpa [hp.2.2, S] using htr.symm
    obtain ⟨mid,hmid,haMid,hdMid⟩ := glue ha hd hmatch
    have hsMid : trace base mid = p := (trace_eq_of_traces haMid hsub).trans he
    obtain ⟨out,hout,houtMid,houtRest⟩ :=
      forest_witness glue rest hr hp (hsub.trans Finset.subset_union_left) hmid hsMid
    have hseen : trace seen out = acc :=
      (trace_eq_of_traces houtMid Finset.subset_union_left).trans haMid
    have hchild : trace (allTaxa t) out = d :=
      (trace_eq_of_traces houtMid Finset.subset_union_right).trans hdMid
    have hon := score_trace (allConstraints t) (allTaxa t) out (all_scopes_in t ht)
    rw [hchild] at hon
    refine ⟨out, by simpa [allTaxaF, Finset.union_assoc] using hout, hseen, ?_⟩
    rw [allConstraintsF, score_append, ← hon, hscore, houtRest, ← hmax]
    rfl

end

theorem bag_optimum_of_separator_extension (glue : SeparatorExtension)
    (t : Bags) (ht : Valid t) {p : Tree} (hp : State (rootBag t) p) :
    (∃ d, State (allTaxa t) d ∧ trace (rootBag t) d = p ∧
      score (allConstraints t) (decode d) = value t p) ∧
    (∀ d, State (allTaxa t) d → trace (rootBag t) d = p →
      score (allConstraints t) (decode d) ≤ value t p) :=
  ⟨bag_witness glue t ht hp, fun _ hd h => bag_upper t ht hp hd h⟩

theorem weighted_witness_of_separator_extension (glue : SeparatorExtension) (t : Bags) (ht : Valid t) :
    ∃ n, Ordinary (allTaxa t) n ∧ score (allConstraints t) n = optimum t ∧
      ∀ m, Ordinary (allTaxa t) m → score (allConstraints t) m ≤ optimum t := by
  let vals : Set Nat := {v | ∃ q, State (rootBag t) q ∧ v = value t q}
  have hb : BddAbove vals := by
    refine ⟨((allConstraints t).map Constraint.weight).sum, ?_⟩
    rintro _ ⟨q, _, rfl⟩
    exact value_bound _ _
  obtain ⟨p₀,hp₀⟩ := state_nonempty (rootBag t)
  have hn : vals.Nonempty := ⟨value t p₀,p₀,hp₀,rfl⟩
  obtain ⟨p,hp,hopt⟩ := Nat.sSup_mem hn hb
  obtain ⟨d,hd,_,hsc⟩ := bag_witness glue t ht hp
  refine ⟨decode d,decode_ordinary hd,hsc.trans hopt.symm,?_⟩
  intro m hm
  obtain ⟨hstate,hdec⟩ := ordinary_code hm
  have htr := trace_substate hstate (root_subset t)
  have hub := bag_upper t ht htr hstate rfl
  rw [hdec] at hub
  exact hub.trans (le_csSup hb ⟨trace (rootBag t) m, htr, rfl⟩)

end TrinetBlocks
