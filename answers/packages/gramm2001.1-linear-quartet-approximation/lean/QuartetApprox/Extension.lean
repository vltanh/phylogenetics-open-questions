module
public import QuartetApprox.Colours
public import QuartetApprox.Triples
@[expose] public section
namespace QuartetApprox

/-- A wholly pruned subtree has an empty summary for a supported query. -/
theorem prune_summary_none (keep : Nat → Bool) (f : Nat → Fragment) (t : Tree Nat)
    (supported : ∀ x∈labels t, keep x=false → f x=.empty) (hp : prune keep t=none) :
    summarize f t=.empty := by
  have h := labels_prune keep t
  rw [hp] at h
  simp only [Option.map_none] at h
  have hfilter : (labels t).filter keep=[] := by
    split at h
    · assumption
    · contradiction
  apply summarize_all_empty
  intro x hx
  apply supported x hx
  cases hk : keep x with
  | false => rfl
  | true =>
    have hm : x∈(labels t).filter keep := by simp [hx,hk]
    simp [hfilter] at hm

/-- Pruning leaves outside a query preserves its exact rooted summary. -/
theorem prune_summary (keep : Nat → Bool) (f : Nat → Fragment) (t u : Tree Nat)
    (supported : ∀ x∈labels t, keep x=false → f x=.empty) (hp : prune keep t=some u) :
    summarize f u=summarize f t := by
  induction t generalizing u with
  | tip x =>
    simp only [prune] at hp
    split at hp
    · cases hp; rfl
    · contradiction
  | fork a b ha hb =>
    have hsa : ∀ x∈labels a, keep x=false → f x=.empty :=
      fun x hx h => supported x (List.mem_append_left _ hx) h
    have hsb : ∀ x∈labels b, keep x=false → f x=.empty :=
      fun x hx h => supported x (List.mem_append_right _ hx) h
    cases hpa : prune keep a with
    | none =>
      cases hpb : prune keep b with
      | none => simp [prune,hpa,hpb] at hp
      | some v =>
        have heq : v=u := by simpa [prune,hpa,hpb] using hp
        subst u
        have hz := prune_summary_none keep f a hsa hpa
        simpa [summarize,hz] using hb v hsb hpb
    | some v =>
      cases hpb : prune keep b with
      | none =>
        have heq : v=u := by simpa [prune,hpa,hpb] using hp
        subst u
        have hz := prune_summary_none keep f b hsb hpb
        simpa [summarize,hz] using ha v hsa hpa
      | some w =>
        have heq : Tree.fork v w=u := by simpa [prune,hpa,hpb] using hp
        subst u
        simp only [summarize,ha v hsa hpa,hb w hsb hpb]

theorem prune_nodup (keep : Nat → Bool) (t u : Tree Nat) (unique : (labels t).Nodup)
    (hp : prune keep t=some u) : (labels u).Nodup := by
  rw [labels_of_prune keep t u hp]
  exact unique.filter keep

@[simp] theorem graftAt_root (t : Tree Nat) (x : Nat) :
    graftAt (clade t) x t=.fork (.tip x) t := by
  cases t <;> simp [graftAt]

theorem graftAt_outside (t : Tree Nat) (e : Finset Nat) (x : Nat) (h : e∉edgeNames t) :
    graftAt e x t=t := by
  induction t with
  | tip y =>
    have hne : e≠{y} := by simpa [edgeNames] using h
    simp [graftAt,hne]
  | fork a b ha hb =>
    have hroot : e≠clade (.fork a b) := by intro he; subst e; exact h (clade_mem_edgeNames _)
    have hna : e∉edgeNames a := fun he => h (List.mem_cons_of_mem _ (List.mem_append_left _ he))
    have hnb : e∉edgeNames b := fun he => h (List.mem_cons_of_mem _ (List.mem_append_right _ he))
    simp only [graftAt,ite_eq_right hroot,ha hna,hb hnb]

theorem graftAt_left (a b : Tree Nat) (e : Finset Nat) (x : Nat)
    (unique : (labels (.fork a b)).Nodup) (he : e∈edgeNames a) :
    graftAt e x (.fork a b)=.fork (graftAt e x a) b := by
  have hn := List.nodup_cons.mp (edgeNames_nodup (.fork a b) unique)
  have hroot : e≠clade (.fork a b) := by intro h; subst e; exact hn.1 (List.mem_append_left _ he)
  have hnb : e∉edgeNames b := by
    intro hb
    exact (List.disjoint_iff_ne.mp (List.disjoint_of_nodup_append hn.2) e he e hb) rfl
  rw [graftAt,ite_eq_right hroot,graftAt_outside b e x hnb]

theorem graftAt_right (a b : Tree Nat) (e : Finset Nat) (x : Nat)
    (unique : (labels (.fork a b)).Nodup) (he : e∈edgeNames b) :
    graftAt e x (.fork a b)=.fork a (graftAt e x b) := by
  have hn := List.nodup_cons.mp (edgeNames_nodup (.fork a b) unique)
  have hroot : e≠clade (.fork a b) := by intro h; subst e; exact hn.1 (List.mem_append_right _ he)
  have hna : e∉edgeNames a := by
    intro ha
    exact (List.disjoint_iff_ne.mp (List.disjoint_of_nodup_append hn.2) e ha e he) rfl
  rw [graftAt,ite_eq_right hroot,graftAt_outside a e x hna]

theorem combine_commutative (a b : Fragment) : combine a b=combine b a := by
  cases a <;> cases b <;> simp [combine,min_comm,max_comm]

theorem anchor_support_away (A : Finset Nat) (x : Nat) (f : Nat → Fragment) (t : Tree Nat)
    (supported : ∀ y, y∉A → y≠x → f y=.empty) (away : x∉clade t) :
    ∀ y∈labels t, decide (y∈A)=false → f y=.empty := by
  intro y hy hk
  apply supported y (of_decide_eq_false hk)
  intro hyx
  subst y
  exact away (by simpa using hy)

theorem anchor_prune_summary (A : Finset Nat) (x : Nat) (f : Nat → Fragment) (t u : Tree Nat)
    (supported : ∀ y, y∉A → y≠x → f y=.empty) (away : x∉clade t)
    (hp : prune (fun y => decide (y∈A)) t=some u) : summarize f u=summarize f t :=
  prune_summary _ f t u (anchor_support_away A x f t supported away) hp

theorem anchor_free_single_summary (A : Finset Nat) (x : Nat) (f : Nat → Fragment) (t : Tree Nat)
    (unique : (labels t).Nodup) (hp : prune (fun y => decide (y∈A)) t=none)
    (present : x∈clade t) (supported : ∀ y, y∉A → y≠x → f y=.empty) :
    summarize f t=f x := by
  apply summarize_unique_label t f unique x (by simpa using present)
  intro y hy hne
  apply supported y _ hne
  intro hyA
  have hc : y∈A∩clade t := Finset.mem_inter.mpr ⟨hyA,by simpa using hy⟩
  rw [clade_of_prune_none A t hp] at hc
  exact Finset.notMem_empty _ hc

theorem anchored_of_prune (A : Finset Nat) (t u : Tree Nat)
    (hp : prune (fun y => decide (y∈A)) t=some u) : (A∩clade t).Nonempty := by
  rw [← clade_of_prune A t u hp]
  exact clade_nonempty u

/-- The true attachment edge reconstructs every query on the anchors and the
new leaf. This is the concrete tree bridge used by the predictor analysis. -/
theorem true_extension_summary (A : Finset Nat) (t B : Tree Nat) (f : Nat → Fragment)
    (unique : (labels t).Nodup) (hp : prune (fun y => decide (y∈A)) t=some B)
    (x : Nat) (present : x∈clade t) (notAnchor : x∉A)
    (supported : ∀ y, y∉A → y≠x → f y=.empty) :
    summarize f (graftAt (truePlace A x t) x B)=summarize f t := by
  induction t generalizing B x with
  | tip y =>
    have hxy : x=y := by simpa using present
    subst x
    simp only [prune] at hp
    split at hp
    · rename_i hkeep
      exact False.elim (notAnchor (of_decide_eq_true hkeep))
    · contradiction
  | fork a b ha hb =>
    have hda : (labels a).Nodup := unique.of_append_left
    have hdb : (labels b).Nodup := unique.of_append_right
    have hd := clades_disjoint a b unique
    have hmem : x∈clade a ∨ x∈clade b := by simpa using present
    cases hpa : prune (fun y => decide (y∈A)) a with
    | none =>
      cases hpb : prune (fun y => decide (y∈A)) b with
      | none => simp [prune,hpa,hpb] at hp
      | some v =>
        have heq : v=B := by simpa [prune,hpa,hpb] using hp
        subst B
        have hA : ¬(A∩clade a).Nonempty := by rw [clade_of_prune_none A a hpa]; simp
        have hB := anchored_of_prune A b v hpb
        rcases hmem with hxa | hxb
        · have haway : x∉clade b := fun hx => Finset.disjoint_left.mp hd hxa hx
          have hsA := anchor_free_single_summary A x f a hda hpa hxa supported
          have hsB := anchor_prune_summary A x f b v supported haway hpb
          have hplace : truePlace A x (.fork a b)=clade v := by
            rw [truePlace,ite_eq_right (fun h => hA h.2),ite_eq_right (fun h => haway h.1)]
            exact (clade_of_prune A (.fork a b) v hp).symm
          rw [hplace,graftAt_root]
          simp only [summarize,hsA,hsB]
        · have haway : x∉clade a := fun hx => Finset.disjoint_left.mp hd hx hxb
          have hsA := prune_summary_none _ f a (anchor_support_away A x f a supported haway) hpa
          rw [truePlace,ite_eq_right (fun h => hA h.2),ite_eq_left ⟨hxb,hB⟩]
          simp only [summarize,hsA,combine_empty_left]
          exact hb v hdb hpb x hxb notAnchor supported
    | some v =>
      cases hpb : prune (fun y => decide (y∈A)) b with
      | none =>
        have heq : v=B := by simpa [prune,hpa,hpb] using hp
        subst B
        have hA := anchored_of_prune A a v hpa
        have hB : ¬(A∩clade b).Nonempty := by rw [clade_of_prune_none A b hpb]; simp
        rcases hmem with hxa | hxb
        · have haway : x∉clade b := fun hx => Finset.disjoint_left.mp hd hxa hx
          have hsB := prune_summary_none _ f b (anchor_support_away A x f b supported haway) hpb
          rw [truePlace,ite_eq_left ⟨hxa,hA⟩]
          simp only [summarize,hsB,combine_empty_right]
          exact ha v hda hpa x hxa notAnchor supported
        · have haway : x∉clade a := fun hx => Finset.disjoint_left.mp hd hx hxb
          have hsA := anchor_prune_summary A x f a v supported haway hpa
          have hsB := anchor_free_single_summary A x f b hdb hpb hxb supported
          have hplace : truePlace A x (.fork a b)=clade v := by
            rw [truePlace,ite_eq_right (fun h => haway h.1),ite_eq_right (fun h => hB h.2)]
            exact (clade_of_prune A (.fork a b) v hp).symm
          rw [hplace,graftAt_root]
          simp only [summarize,hsA,hsB]
          exact combine_commutative _ _
      | some w =>
        have heq : Tree.fork v w=B := by simpa [prune,hpa,hpb] using hp
        subst B
        have hnd := prune_nodup _ (.fork a b) (.fork v w) unique hp
        have hA := anchored_of_prune A a v hpa
        have hB := anchored_of_prune A b w hpb
        rcases hmem with hxa | hxb
        · have haway : x∉clade b := fun hx => Finset.disjoint_left.mp hd hxa hx
          rw [truePlace,ite_eq_left ⟨hxa,hA⟩,
            graftAt_left v w _ x hnd (truePlace_mem_edges A x a v hpa)]
          simp only [summarize]
          rw [ha v hda hpa x hxa notAnchor supported,
            anchor_prune_summary A x f b w supported haway hpb]
        · have haway : x∉clade a := fun hx => Finset.disjoint_left.mp hd hx hxb
          rw [truePlace,ite_eq_right (fun h => haway h.1),ite_eq_left ⟨hxb,hB⟩,
            graftAt_right v w _ x hnd (truePlace_mem_edges A x b w hpb)]
          simp only [summarize]
          rw [anchor_prune_summary A x f a v supported haway hpa,
            hb w hdb hpb x hxb notAnchor supported]

/-- Grafting at one genuine edge inserts the new label exactly once. -/
theorem graft_count (B : Tree Nat) (e : Finset Nat) (x y : Nat)
    (unique : (labels B).Nodup) (he : e∈edgeNames B) :
    (labels (graftAt e x B)).count y=(if y=x then 1 else 0)+(labels B).count y := by
  induction B generalizing e with
  | tip a =>
    have heq : e={a} := by simpa [edgeNames] using he
    subst e
    by_cases hy : y=x
    · subst y; simp [graftAt,labels,List.count_cons,Nat.add_comm]
    · simp [graftAt,labels,List.count_cons,hy,Ne.symm hy]
  | fork a b ha hb =>
    by_cases hroot : e=clade (.fork a b)
    · subst e
      rw [graftAt_root]
      by_cases hy : y=x
      · subst y; simp [labels,Nat.add_comm]
      · simp [labels,hy,Ne.symm hy]
    · have hab : e∈edgeNames a++edgeNames b := by
        rcases List.mem_cons.mp he with hh | hh
        · exact False.elim (hroot hh)
        · exact hh
      rcases List.mem_append.mp hab with hea | heb
      · rw [graftAt_left a b e x unique hea]
        simp only [labels,List.count_append]
        rw [ha e unique.of_append_left hea]
        omega
      · rw [graftAt_right a b e x unique heb]
        simp only [labels,List.count_append]
        rw [hb e unique.of_append_right heb]
        omega

theorem graft_nodup (B : Tree Nat) (e : Finset Nat) (x : Nat)
    (unique : (labels B).Nodup) (he : e∈edgeNames B) (fresh : x∉clade B) :
    (labels (graftAt e x B)).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro y
  rw [graft_count B e x y unique he]
  by_cases hy : y=x
  · subst y
    have hz : (labels B).count x=0 := List.count_eq_zero.mpr (by simpa using fresh)
    simp [hz]
  · simpa [hy] using List.nodup_iff_count_le_one.mp unique y

theorem graft_mem (B : Tree Nat) (e : Finset Nat) (x y : Nat)
    (unique : (labels B).Nodup) (he : e∈edgeNames B) :
    y∈clade (graftAt e x B) ↔ y=x ∨ y∈clade B := by
  simp only [mem_clade,← List.count_pos_iff,graft_count B e x y unique he]
  by_cases hy : y=x <;> simp [hy]

@[simp] theorem graft_clade (B : Tree Nat) (e : Finset Nat) (x : Nat)
    (unique : (labels B).Nodup) (he : e∈edgeNames B) :
    clade (graftAt e x B)=insert x (clade B) := by
  ext y
  simp [graft_mem B e x y unique he]

/-- A restriction with exactly two selected leaves is their unordered pair. -/
theorem two_selected_summary (t : Tree Nat) (f : Nat → Fragment)
    (unique : (labels t).Nodup) (a b : Nat) (presentA : a∈clade t) (presentB : b∈clade t)
    (different : a≠b) (supported : ∀ y∈labels t, y≠a → y≠b → f y=.empty) :
    summarize f t=combine (f a) (f b) := by
  induction t generalizing a b with
  | tip x =>
    have ha : a=x := by simpa using presentA
    have hb : b=x := by simpa using presentB
    exact False.elim (different (ha.trans hb.symm))
  | fork l r hl hr =>
    have hdl : (labels l).Nodup := unique.of_append_left
    have hdr : (labels r).Nodup := unique.of_append_right
    have hd := clades_disjoint l r unique
    have ha : a∈clade l ∨ a∈clade r := by simpa using presentA
    have hb : b∈clade l ∨ b∈clade r := by simpa using presentB
    rcases ha with hal | har <;> rcases hb with hbl | hbr
    · have hleft := hl hdl a b hal hbl different
        (fun y hy => supported y (List.mem_append_left _ hy))
      have hright : summarize f r=.empty := by
        apply summarize_all_empty
        intro y hy
        apply supported y (List.mem_append_right _ hy)
        · intro hya; subst y; exact Finset.disjoint_left.mp hd hal (by simpa using hy)
        · intro hyb; subst y; exact Finset.disjoint_left.mp hd hbl (by simpa using hy)
      simp [summarize,hleft,hright]
    · have hleft : summarize f l=f a := by
        apply summarize_unique_label l f hdl a (by simpa using hal)
        intro y hy hya
        apply supported y (List.mem_append_left _ hy) hya
        intro hyb; subst y; exact Finset.disjoint_left.mp hd (by simpa using hy) hbr
      have hright : summarize f r=f b := by
        apply summarize_unique_label r f hdr b (by simpa using hbr)
        intro y hy hyb
        apply supported y (List.mem_append_right _ hy) _ hyb
        intro hya; subst y; exact Finset.disjoint_left.mp hd hal (by simpa using hy)
      simp only [summarize,hleft,hright]
    · have hleft : summarize f l=f b := by
        apply summarize_unique_label l f hdl b (by simpa using hbl)
        intro y hy hyb
        apply supported y (List.mem_append_left _ hy) _ hyb
        intro hya; subst y; exact Finset.disjoint_left.mp hd (by simpa using hy) har
      have hright : summarize f r=f a := by
        apply summarize_unique_label r f hdr a (by simpa using har)
        intro y hy hya
        apply supported y (List.mem_append_right _ hy) hya
        intro hyb; subst y; exact Finset.disjoint_left.mp hd hbl (by simpa using hy)
      simp only [summarize,hleft,hright]
      exact combine_commutative _ _
    · have hright := hr hdr a b har hbr different
        (fun y hy => supported y (List.mem_append_right _ hy))
      have hleft : summarize f l=.empty := by
        apply summarize_all_empty
        intro y hy
        apply supported y (List.mem_append_left _ hy)
        · intro hya; subst y; exact Finset.disjoint_left.mp hd (by simpa using hy) har
        · intro hyb; subst y; exact Finset.disjoint_left.mp hd (by simpa using hy) hbr
      simp [summarize,hleft,hright]

/-- If both anchor leaves lie below an edge, the new leaf is their outgroup. -/
theorem graft_inside_summary (B : Tree Nat) (e : Finset Nat) (x a b : Nat) (f : Nat → Fragment)
    (unique : (labels B).Nodup) (he : e∈edgeNames B) (fresh : x∉clade B)
    (ha : a∈e) (hb : b∈e) (different : a≠b)
    (supported : ∀ y∈labels B, y≠a → y≠b → f y=.empty) :
    summarize f (graftAt e x B)=combine (f x) (combine (f a) (f b)) := by
  induction B generalizing e with
  | tip y =>
    have heq : e={y} := by simpa [edgeNames] using he
    have hay : a=y := by simpa [heq] using ha
    have hby : b=y := by simpa [heq] using hb
    exact False.elim (different (hay.trans hby.symm))
  | fork l r hl hr =>
    by_cases hroot : e=clade (.fork l r)
    · subst e
      rw [graftAt_root]
      have hs := two_selected_summary (.fork l r) f unique a b ha hb different supported
      simpa only [summarize] using congrArg (fun z => combine (f x) z) hs
    · have hkids : e∈edgeNames l++edgeNames r := by
        rcases List.mem_cons.mp he with hh | hh
        · exact False.elim (hroot hh)
        · exact hh
      have hd := clades_disjoint l r unique
      rcases List.mem_append.mp hkids with hel | her
      · have hal := edgeName_subset l e hel ha
        have hbl := edgeName_subset l e hel hb
        have hfl : x∉clade l := fun hx => fresh (by simp [hx])
        have hs := hl e unique.of_append_left hel hfl ha hb
          (fun y hy => supported y (List.mem_append_left _ hy))
        have hz : summarize f r=.empty := by
          apply summarize_all_empty
          intro y hy
          apply supported y (List.mem_append_right _ hy)
          · intro h; subst y; exact Finset.disjoint_left.mp hd hal (by simpa using hy)
          · intro h; subst y; exact Finset.disjoint_left.mp hd hbl (by simpa using hy)
        rw [graftAt_left l r e x unique hel]
        simp only [summarize,hs,hz,combine_empty_right]
      · have har := edgeName_subset r e her ha
        have hbr := edgeName_subset r e her hb
        have hfr : x∉clade r := fun hx => fresh (by simp [hx])
        have hs := hr e unique.of_append_right her hfr ha hb
          (fun y hy => supported y (List.mem_append_right _ hy))
        have hz : summarize f l=.empty := by
          apply summarize_all_empty
          intro y hy
          apply supported y (List.mem_append_left _ hy)
          · intro h; subst y; exact Finset.disjoint_left.mp hd (by simpa using hy) har
          · intro h; subst y; exact Finset.disjoint_left.mp hd (by simpa using hy) hbr
        rw [graftAt_right l r e x unique her]
        simp only [summarize,hz,hs,combine_empty_left]

theorem graft_pair_summary (B : Tree Nat) (e : Finset Nat) (x a : Nat) (f : Nat → Fragment)
    (unique : (labels B).Nodup) (he : e∈edgeNames B) (fresh : x∉clade B) (ha : a∈clade B)
    (supported : ∀ y∈labels B, y≠a → f y=.empty) :
    summarize f (graftAt e x B)=combine (f x) (f a) := by
  apply two_selected_summary (graftAt e x B) f (graft_nodup B e x unique he fresh) x a
  · exact (graft_mem B e x x unique he).mpr (Or.inl rfl)
  · exact (graft_mem B e x a unique he).mpr (Or.inr ha)
  · intro h; subst x; exact fresh ha
  · intro y hy hneX hneA
    have hm : y∈clade (graftAt e x B) := by simpa using hy
    rcases (graft_mem B e x y unique he).mp hm with h | h
    · exact False.elim (hneX h)
    · exact supported y (by simpa using h) hneA

/-- One anchor below the edge and one outside make the latter the outgroup. -/
theorem graft_outside_summary (B : Tree Nat) (e : Finset Nat) (x a b : Nat) (f : Nat → Fragment)
    (unique : (labels B).Nodup) (he : e∈edgeNames B) (fresh : x∉clade B)
    (ha : a∈e) (hb : b∈clade B) (outside : b∉e) (different : a≠b)
    (supported : ∀ y∈labels B, y≠a → y≠b → f y=.empty) :
    summarize f (graftAt e x B)=combine (f b) (combine (f x) (f a)) := by
  induction B generalizing e with
  | tip y =>
    have heq : e={y} := by simpa [edgeNames] using he
    have hby : b=y := by simpa using hb
    subst b
    exact False.elim (outside (by simp [heq]))
  | fork l r hl hr =>
    have hroot : e≠clade (.fork l r) := by intro h; subst e; exact outside hb
    have hkids : e∈edgeNames l++edgeNames r := by
      rcases List.mem_cons.mp he with hh | hh
      · exact False.elim (hroot hh)
      · exact hh
    have hd := clades_disjoint l r unique
    have hbmem : b∈clade l ∨ b∈clade r := by simpa using hb
    rcases List.mem_append.mp hkids with hel | her
    · have hal := edgeName_subset l e hel ha
      have hfl : x∉clade l := fun hx => fresh (by simp [hx])
      rw [graftAt_left l r e x unique hel]
      rcases hbmem with hbl | hbr
      · have hs := hl e unique.of_append_left hel hfl ha hbl outside
          (fun y hy => supported y (List.mem_append_left _ hy))
        have hz : summarize f r=.empty := by
          apply summarize_all_empty
          intro y hy
          apply supported y (List.mem_append_right _ hy)
          · intro h; subst y; exact Finset.disjoint_left.mp hd hal (by simpa using hy)
          · intro h; subst y; exact Finset.disjoint_left.mp hd hbl (by simpa using hy)
        simp only [summarize,hs,hz,combine_empty_right]
      · have hs : summarize f (graftAt e x l)=combine (f x) (f a) := by
          apply graft_pair_summary l e x a f unique.of_append_left hel hfl hal
          intro y hy hne
          apply supported y (List.mem_append_left _ hy) hne
          intro h; subst y; exact Finset.disjoint_left.mp hd (by simpa using hy) hbr
        have ht : summarize f r=f b := by
          apply summarize_unique_label r f unique.of_append_right b (by simpa using hbr)
          intro y hy hne
          apply supported y (List.mem_append_right _ hy) _ hne
          intro h; subst y; exact Finset.disjoint_left.mp hd hal (by simpa using hy)
        simp only [summarize,hs,ht]
        exact combine_commutative _ _
    · have har := edgeName_subset r e her ha
      have hfr : x∉clade r := fun hx => fresh (by simp [hx])
      rw [graftAt_right l r e x unique her]
      rcases hbmem with hbl | hbr
      · have hs : summarize f (graftAt e x r)=combine (f x) (f a) := by
          apply graft_pair_summary r e x a f unique.of_append_right her hfr har
          intro y hy hne
          apply supported y (List.mem_append_right _ hy) hne
          intro h; subst y; exact Finset.disjoint_left.mp hd hbl (by simpa using hy)
        have ht : summarize f l=f b := by
          apply summarize_unique_label l f unique.of_append_left b (by simpa using hbl)
          intro y hy hne
          apply supported y (List.mem_append_left _ hy) _ hne
          intro h; subst y; exact Finset.disjoint_left.mp hd (by simpa using hy) har
        simp only [summarize,ht,hs]
      · have hs := hr e unique.of_append_right her hfr ha hbr outside
          (fun y hy => supported y (List.mem_append_right _ hy))
        have hz : summarize f l=.empty := by
          apply summarize_all_empty
          intro y hy
          apply supported y (List.mem_append_left _ hy)
          · intro h; subst y; exact Finset.disjoint_left.mp hd (by simpa using hy) har
          · intro h; subst y; exact Finset.disjoint_left.mp hd (by simpa using hy) hbr
        simp only [summarize,hz,hs,combine_empty_left]

end QuartetApprox
