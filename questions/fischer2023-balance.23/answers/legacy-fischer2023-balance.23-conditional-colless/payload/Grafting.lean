import HierarchyMoments

namespace ConditionalColless.Grafting
open Finset

/-- A clade contracted to its own least taxon. This convention preserves the
canonical orientation of every node above the graft. -/
structure Site where
  taxa : Finset ℕ
  nonempty : taxa.Nonempty

namespace Site
def anchor (s : Site) := s.taxa.min' s.nonempty
theorem anchor_mem (s : Site) : s.anchor∈s.taxa := min'_mem ..
def clean (s : Site) (D : Finset ℕ) := ∀ i∈D, i∈s.taxa → i=s.anchor
def expand (s : Site) (D : Finset ℕ) := if s.anchor∈D then D∪s.taxa else D
def contract (s : Site) (D : Finset ℕ) := D \ (s.taxa.erase s.anchor)

theorem clean_sub (s : Site) {A B : Finset ℕ} (c:s.clean B) (h:A⊆B) : s.clean A :=
  fun _ e => c _ (h e)

theorem clean_contract (s : Site) (D : Finset ℕ) : s.clean (s.contract D) := by
  intro i hi ti
  have h:= (mem_sdiff.mp hi).2
  by_contra ne
  exact h (mem_erase.mpr ⟨ne,ti⟩)

theorem contract_sub (s : Site) (D : Finset ℕ) : s.contract D⊆D := sdiff_subset

theorem contract_expand (s : Site) {D : Finset ℕ} (c:s.clean D) : s.contract (s.expand D)=D := by
  ext i
  simp only [contract,expand,mem_sdiff,mem_erase]
  by_cases ha:s.anchor∈D
  · simp only [ha,if_true,mem_union]
    constructor
    · rintro ⟨h,d⟩;rcases h with h|h
      · exact h
      · by_cases eq:i=s.anchor
        · simpa [eq] using ha
        · exact False.elim (d ⟨eq,h⟩)
    · intro h;exact ⟨Or.inl h,fun ⟨ne,t⟩=>ne (c i h t)⟩
  · simp only [ha,if_false];exact ⟨And.left,fun h=>⟨h,fun ⟨n,t⟩=>n (c i h t)⟩⟩

theorem expand_mono (s : Site) {A B : Finset ℕ} (ab:A⊆B) : s.expand A⊆s.expand B := by
  unfold expand;split_ifs with ha hb hb
  · exact union_subset_union_left ab
  · exact False.elim (hb (ab ha))
  · exact ab.trans subset_union_left
  · exact ab

theorem expand_contains (s : Site) (A : Finset ℕ) : A⊆s.expand A := by
  unfold expand;split <;> simp

theorem expand_union (s : Site) (A B : Finset ℕ) : s.expand (A∪B)=s.expand A∪s.expand B := by
  ext i;by_cases a:s.anchor∈A <;> by_cases b:s.anchor∈B <;>
    simp [expand,a,b,or_assoc,or_left_comm,or_comm]

theorem expand_min (s : Site) (A : Finset ℕ) : (s.expand A).min=A.min := by
  unfold expand;split_ifs with h
  · rw [min_union,inf_eq_left]
    exact (min_le h).trans (le_of_eq (coe_min' s.nonempty))
  · rfl

theorem expand_disjoint (s : Site) {A B : Finset ℕ} (clean:s.clean (A∪B)) (ab:Disjoint A B) :
    Disjoint (s.expand A) (s.expand B) := by
  have ca := s.clean_sub clean (show A⊆A∪B from subset_union_left)
  have cb := s.clean_sub clean (show B⊆A∪B from subset_union_right)
  rw [disjoint_left] at ab ⊢
  intro i ia ib
  unfold expand at ia ib
  split_ifs at ia ib with a b b
  · exact ab a b
  · rcases mem_union.mp ia with ia|ti
    · exact ab ia ib
    · exact b (cb i ib ti ▸ ib)
  · rcases mem_union.mp ib with ib|ti
    · exact ab ia ib
    · exact a (ca i ia ti ▸ ia)
  · exact ab ia ib

end Site

theorem labels_nonempty (t : Binary) : (labels t).Nonempty := by
  induction t with
  | tip i => exact singleton_nonempty _
  | fork l r ih _ => exact ih.mono subset_union_left

theorem self_display (t : Binary) : displays (labels t) t := by cases t <;> simp [displays,labels]

theorem displayed_sub {C : Finset ℕ} {t : Binary} (h:displays C t) : C⊆labels t := by
  induction t with
  | tip x => exact h.le
  | fork l r il ir =>
    rcases h with h|h|h
    · exact h.le
    · exact (il h).trans subset_union_left
    · exact (ir h).trans subset_union_right

theorem tip_display {i : ℕ} {t : Binary} (h:i∈labels t) : displays {i} t := by
  induction t with
  | tip x => exact congrArg singleton (mem_singleton.mp h)
  | fork l r il ir =>
    rcases mem_union.mp h with h|h
    · exact Or.inr (Or.inl (il h))
    · exact Or.inr (Or.inr (ir h))

abbrev Good (t : Binary) := Valid ∅ (labels t) t

theorem fork_good (l r : Binary) : Good (.fork l r) ↔ Good l ∧ Good r ∧
    Disjoint (labels l) (labels r) ∧ (labels l).min=(labels (.fork l r)).min := by
  constructor
  · rintro ⟨A,h,hl,hr⟩
    obtain ⟨_,_,_,o,_⟩ := mem_filter.mp h
    have a:=valid_labels hl;have b:=valid_labels hr
    refine ⟨by simpa only [Good,a] using hl,by simpa only [Good,b] using hr,?_,a ▸ o⟩
    rw [a,b];exact disjoint_sdiff
  · rintro ⟨hl,hr,d,o⟩
    have dif : labels (.fork l r)\labels l=labels r := by
      change (labels l∪labels r)\labels l=_
      rw [union_sdiff_left,sdiff_eq_self_of_disjoint d.symm]
    refine ⟨labels l,mem_filter.mpr ⟨mem_powerset.mpr subset_union_left,labels_nonempty l,?_,o,by simp⟩,hl,?_⟩
    · rw [dif];exact labels_nonempty r
    · rwa [dif]

def graft (x : ℕ) (inside : Binary) : Binary → Binary
  | .tip i => if i=x then inside else .tip i
  | .fork l r => .fork (graft x inside l) (graft x inside r)

theorem graft_labels (s : Site) {u : Binary} (hu:labels u=s.taxa) (t : Binary) :
    labels (graft s.anchor u t)=s.expand (labels t) := by
  induction t with
  | tip i =>
    by_cases e:i=s.anchor
    · subst i;simp [graft,labels,Site.expand,hu,s.anchor_mem]
    · simp [graft,labels,Site.expand,e,Ne.symm e]
  | fork l r il ir => simp [graft,labels,il,ir,s.expand_union]

theorem graft_good (s : Site) {u t : Binary} (goodU:Good u) (hu:labels u=s.taxa)
    (good:Good t) (clean:s.clean (labels t)) : Good (graft s.anchor u t) := by
  induction t with
  | tip i => by_cases e:i=s.anchor <;> simp [graft,e,goodU,Good,Valid,labels]
  | fork l r il ir =>
    obtain ⟨gl,gr,d,o⟩ := (fork_good l r).mp good
    apply (fork_good ..).mpr
    refine ⟨il gl (s.clean_sub clean subset_union_left),ir gr (s.clean_sub clean subset_union_right),?_,?_⟩
    · rw [graft_labels s hu,graft_labels s hu];exact s.expand_disjoint clean d
    · change (labels (graft s.anchor u l)).min=(labels (graft s.anchor u (.fork l r))).min
      simpa only [graft_labels s hu,s.expand_min] using o


namespace Site
@[simp] theorem anchor_expand (s : Site) (A : Finset ℕ) : s.anchor∈s.expand A ↔ s.anchor∈A := by
  unfold expand;split_ifs <;> simp_all
@[simp] theorem anchor_contract (s : Site) (A : Finset ℕ) : s.anchor∈s.contract A ↔ s.anchor∈A := by
  simp [contract]

theorem contract_union (s : Site) (A B : Finset ℕ) : s.contract (A∪B)=s.contract A∪s.contract B := by
  ext i;simp [contract];tauto

theorem contract_taxa (s : Site) : s.contract s.taxa={s.anchor} := by
  ext i;simp only [contract,mem_sdiff,mem_erase,mem_singleton]
  constructor
  · rintro ⟨a,h⟩;by_contra ne;exact h ⟨ne,a⟩
  · rintro rfl;exact ⟨s.anchor_mem,by simp⟩

theorem expand_contract_of_subset (s : Site) {D : Finset ℕ} (sub:s.taxa⊆D) : s.expand (s.contract D)=D := by
  have ha := (s.anchor_contract D).mpr (sub s.anchor_mem)
  rw [expand,if_pos ha]
  apply Subset.antisymm (union_subset (s.contract_sub D) sub)
  intro i hi
  by_cases t:i∈s.taxa
  · exact mem_union_right _ t
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,fun h=>t (mem_erase.mp h).2⟩)

theorem contract_of_disjoint (s : Site) {D : Finset ℕ} (dis:Disjoint D s.taxa) : s.contract D=D :=
  sdiff_eq_self_of_disjoint (dis.mono_right (erase_subset ..))

theorem expand_contract_min (s : Site) {A : Finset ℕ} (sub:s.taxa⊆A) : (s.contract A).min=A.min := by
  rw [←s.expand_min, s.expand_contract_of_subset sub]

end Site

theorem graft_absent (x : ℕ) (u t : Binary) (absent:x∉labels t) : graft x u t=t := by
  induction t with
  | tip i => simp [labels] at absent;simp [graft,Ne.symm absent]
  | fork l r il ir =>
    simp only [labels,mem_union,not_or] at absent
    simp [graft,il absent.1,ir absent.2]

/-- Extract the subtree at a displayed clade and replace it by its minimum leaf. -/
theorem ungraft (s : Site) {t : Binary} (ok:Good t) (shown:displays s.taxa t) :
    ∃ u v, Good u ∧ labels u=s.taxa ∧ Good v ∧ labels v=s.contract (labels t) ∧ graft s.anchor u v=t := by
  have root {e:Binary} (g:Good e) (eq:s.taxa=labels e) :
      ∃ u v, Good u ∧ labels u=s.taxa ∧ Good v ∧ labels v=s.contract (labels e) ∧ graft s.anchor u v=e := by
    refine ⟨e,.tip s.anchor,g,eq.symm,rfl,?_,by simp [graft]⟩
    rw [←eq,s.contract_taxa];rfl
  induction t with
  | tip i => exact root ok shown
  | fork l r il ir =>
    obtain ⟨gl,gr,d,o⟩ := (fork_good ..).mp ok
    rcases shown with eq|left|right
    · exact root ok eq
    · have sub := displayed_sub left
      have dis := d.symm.mono_right sub
      obtain ⟨u,v,gu,lu,gv,lv,g⟩ := il gl left
      have mn := s.expand_contract_min sub
      have dr := s.contract_of_disjoint dis
      have na : s.anchor∉labels r := fun a=>disjoint_left.mp dis a s.anchor_mem
      refine ⟨u,.fork v r,gu,lu,(fork_good ..).mpr ⟨gv,gr,?_,?_⟩,?_,?_⟩
      · rw [lv];exact d.mono_left (s.contract_sub _)
      · simpa only [labels,min_union,lv,mn] using o
      · simp only [labels,lv,s.contract_union,dr]
      · simp [graft,g,graft_absent _ _ _ na]
    · have sub := displayed_sub right
      have dis := d.mono_right sub
      obtain ⟨u,v,gu,lu,gv,lv,g⟩ := ir gr right
      have mn := s.expand_contract_min sub
      have dl := s.contract_of_disjoint dis
      have na : s.anchor∉labels l := fun a=>disjoint_left.mp dis a s.anchor_mem
      refine ⟨u,.fork l v,gu,lu,(fork_good ..).mpr ⟨gl,gv,?_,?_⟩,?_,?_⟩
      · rw [lv];exact d.mono_right (s.contract_sub _)
      · simpa only [labels,min_union,lv,mn] using o
      · simp only [labels,lv,s.contract_union,dl]
      · simp [graft,g,graft_absent _ _ _ na]

def drop (s : Site) : Binary → Binary
  | .tip i => .tip i
  | .fork l r => if labels (.fork l r)=s.taxa then .tip s.anchor else .fork (drop s l) (drop s r)

def extracted (s : Site) : Binary → Binary
  | .tip i => .tip i
  | .fork l r => if labels (.fork l r)=s.taxa then .fork l r
      else if s.anchor∈labels l then extracted s l else extracted s r

theorem drop_root (s : Site) {u : Binary} (lab:labels u=s.taxa) : drop s u=.tip s.anchor := by
  cases u with
  | tip i =>
    have m := s.anchor_mem;rw [←lab] at m
    simp only [labels,mem_singleton] at m;rw [m];rfl
  | fork l r => simp [drop,lab]

theorem extract_root (s : Site) {u : Binary} (lab:labels u=s.taxa) : extracted s u=u := by
  cases u with
  | tip i => rfl
  | fork l r => simp [extracted,lab]

private theorem fork_not_taxa (s : Site) {u l r : Binary} (hu:labels u=s.taxa)
    (g:Good (.fork l r)) (c:s.clean (labels (.fork l r))) :
    labels (.fork (graft s.anchor u l) (graft s.anchor u r))≠s.taxa := by
  intro eq
  change labels (graft s.anchor u (.fork l r))=s.taxa at eq
  rw [graft_labels s hu] at eq
  have collapse := congrArg s.contract eq
  rw [s.contract_expand c,s.contract_taxa] at collapse
  obtain ⟨a,ha⟩ := labels_nonempty l
  obtain ⟨b,hb⟩ := labels_nonempty r
  have la : a∈labels (.fork l r) := mem_union_left _ ha
  have lb : b∈labels (.fork l r) := mem_union_right _ hb
  rw [collapse,mem_singleton] at la lb
  apply disjoint_left.mp ((fork_good ..).mp g).2.2.1 ha
  rwa [la,←lb]

theorem drop_graft (s : Site) {u t : Binary} (lu:labels u=s.taxa) (g:Good t)
    (c:s.clean (labels t)) : drop s (graft s.anchor u t)=t := by
  induction t with
  | tip i =>
    by_cases e:i=s.anchor
    · subst i;simp [graft,drop_root s lu]
    · simp [graft,e,drop]
  | fork l r il ir =>
    have h := (fork_good ..).mp g
    simp only [graft,drop,if_neg (fork_not_taxa s lu g c),
      il h.1 (s.clean_sub c subset_union_left),ir h.2.1 (s.clean_sub c subset_union_right)]

theorem extracted_graft (s : Site) {u t : Binary} (lu:labels u=s.taxa) (g:Good t)
    (c:s.clean (labels t)) (a:s.anchor∈labels t) : extracted s (graft s.anchor u t)=u := by
  induction t with
  | tip i =>
    have e:=mem_singleton.mp a
    simp [graft,e.symm,extract_root s lu]
  | fork l r il ir =>
    have h := (fork_good ..).mp g
    simp only [graft,extracted,if_neg (fork_not_taxa s lu g c),graft_labels s lu,s.anchor_expand]
    split_ifs with al
    · exact il h.1 (s.clean_sub c subset_union_left) al
    · exact ir h.2.1 (s.clean_sub c subset_union_right) ((mem_union.mp a).resolve_left al)


theorem display_graft (s : Site) {u : Binary} (lu:labels u=s.taxa) (t : Binary) (E : Finset ℕ) :
    displays E (graft s.anchor u t) ↔
      (∃ C,displays C t ∧ s.expand C=E) ∨ (s.anchor∈labels t ∧ displays E u) := by
  induction t with
  | tip i =>
    by_cases eq:i=s.anchor
    · subst i
      simp only [graft,if_pos rfl,labels,mem_singleton,true_and,displays,exists_eq_left]
      have root : s.expand {s.anchor}=s.taxa := by simp [Site.expand,s.anchor_mem]
      rw [root]
      exact ⟨Or.inr,fun h=>h.elim (fun e=>e ▸ lu ▸ self_display u) id⟩
    · simp [graft,eq,Ne.symm eq,labels,displays,Site.expand,eq_comm]
  | fork l r il ir =>
    change (E=labels (graft s.anchor u (.fork l r)) ∨ displays E (graft s.anchor u l) ∨
      displays E (graft s.anchor u r)) ↔ _
    rw [graft_labels s lu,il,ir]
    simp only [displays,labels,mem_union]
    constructor
    · rintro (root|(⟨C,left,eq⟩|⟨a,e⟩)|(⟨C,right,eq⟩|⟨a,e⟩))
      · exact Or.inl ⟨_,Or.inl rfl,root.symm⟩
      · exact Or.inl ⟨C,Or.inr (Or.inl left),eq⟩
      · exact Or.inr ⟨Or.inl a,e⟩
      · exact Or.inl ⟨C,Or.inr (Or.inr right),eq⟩
      · exact Or.inr ⟨Or.inr a,e⟩
    · rintro (⟨C,root|left|right,eq⟩|⟨al|ar,e⟩)
      · exact Or.inl (eq.symm.trans (congrArg s.expand root))
      · exact Or.inr (Or.inl (Or.inl ⟨C,left,eq⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨C,right,eq⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨al,e⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ar,e⟩))

def Site.extend (s : Site) (K : Finset (Finset ℕ)) := insert s.taxa (K.image s.expand)

noncomputable def insertClade (s : Site) (D : Finset ℕ) (K : Finset (Finset ℕ)) (a:s.anchor∈D)
    (c:s.clean D) (bound:∀ C∈K,C⊆D) :
    Refinements ∅ s.taxa × Refinements K D → Refinements (s.extend K) (s.expand D) := fun p=>by
  let u:=p.1.val
  let v:=p.2.val
  have lu : labels u=s.taxa := valid_labels p.1.property.1
  have lv : labels v=D := valid_labels p.2.property.1
  have gu : Good u := by simpa only [Good,lu] using p.1.property.1
  have gv : Good v := by simpa only [Good,lv] using p.2.property.1
  have good := graft_good s gu lu gv (lv ▸ c)
  have lab := (graft_labels s lu v).trans (congrArg s.expand lv)
  refine ⟨graft s.anchor u v,by simpa only [Good,lab] using good,?_⟩
  intro E mem ne _
  apply (display_graft s lu v E).mpr
  rcases mem_insert.mp mem with root|h
  · exact Or.inr ⟨lv ▸ a,root ▸ lu ▸ self_display u⟩
  · obtain ⟨C,ck,rfl⟩:=mem_image.mp h
    have cn : C.Nonempty := by
      by_contra! empty
      rw [not_nonempty_iff_eq_empty.mp empty] at ne
      simp [Site.expand] at ne
    exact Or.inl ⟨C,p.2.property.2 C ck cn (bound C ck),rfl⟩

theorem insertClade_bijective (s : Site) (D : Finset ℕ) (K : Finset (Finset ℕ)) (a:s.anchor∈D)
    (c:s.clean D) (bound:∀ C∈K,C⊆D) : Function.Bijective (insertClade s D K a c bound) := by
  constructor
  · rintro ⟨u,v⟩ ⟨u',v'⟩ eq
    have e : graft s.anchor u.val v.val=graft s.anchor u'.val v'.val := congrArg Subtype.val eq
    have recov (b:Refinements ∅ s.taxa) (t:Refinements K D) :
        drop s (graft s.anchor b.val t.val)=t.val ∧ extracted s (graft s.anchor b.val t.val)=b.val := by
      have lt:=valid_labels t.property.1
      have gu:=valid_labels b.property.1
      have gt : Good t.val := by simpa only [Good,lt] using t.property.1
      have cl : s.clean (labels t.val) := by rwa [lt]
      have an : s.anchor∈labels t.val := by rwa [lt]
      exact ⟨drop_graft s gu gt cl,extracted_graft s gu gt cl an⟩
    have e1 := congrArg (drop s) e
    have e2 := congrArg (extracted s) e
    rw [(recov ..).1,(recov ..).1] at e1
    rw [(recov ..).2,(recov ..).2] at e2
    exact Prod.ext (Subtype.ext e2) (Subtype.ext e1)
  · rintro ⟨t,g,all⟩
    have lt:=valid_labels g
    have gs : Good t := by simpa only [Good,lt] using g
    have sub : s.taxa⊆s.expand D := by rw [Site.expand,if_pos a];exact subset_union_right
    have sh:=all s.taxa (mem_insert_self ..) s.nonempty sub
    obtain ⟨u,v,gu,lu,gv,lv,eq⟩:=ungraft s gs sh
    rw [lt,s.contract_expand c] at lv
    have outer (C) (hC:C∈K) (cn:C.Nonempty) (cd:C⊆D) : displays C v := by
      have dh:=all (s.expand C) (mem_insert_of_mem (mem_image_of_mem _ hC))
        (cn.mono (s.expand_contains C)) (s.expand_mono cd)
      rw [←eq,display_graft s lu] at dh
      rcases dh with ⟨B,dB,e⟩|⟨_,inner⟩
      · have bc : s.clean B := s.clean_sub c (lv ▸ displayed_sub dB)
        have id := congrArg s.contract e
        rw [s.contract_expand bc,s.contract_expand (s.clean_sub c cd)] at id
        rwa [←id]
      · have ins : C⊆s.taxa := (s.expand_contains C).trans (lu ▸ displayed_sub inner)
        obtain ⟨i,hi⟩ := cn
        have ce : C={s.anchor} := Subset.antisymm
          (fun z hz=>mem_singleton.mpr (c z (cd hz) (ins hz)))
          (singleton_subset_iff.mpr (c i (cd hi) (ins hi) ▸ hi))
        rw [ce];exact tip_display (lv ▸ a)
    let uu : Refinements ∅ s.taxa := ⟨u,by simpa only [Good,lu] using gu,by simp⟩
    let vv : Refinements K D := ⟨v,by simpa only [Good,lv] using gv,outer⟩
    exact ⟨(uu,vv),Subtype.ext eq⟩

/-- Inner and outer freely chosen labelled resolutions parametrize the entire
global sample satisfying the enlarged list of required clades. -/
noncomputable def graftEquiv (s : Site) (D : Finset ℕ) (K : Finset (Finset ℕ)) (a:s.anchor∈D)
    (c:s.clean D) (bound:∀ C∈K,C⊆D) :
    Refinements ∅ s.taxa × Refinements K D ≃ Refinements (s.extend K) (s.expand D) :=
  Equiv.ofBijective _ (insertClade_bijective s D K a c bound)

def Site.weights (s : Site) (w : ℕ→ℕ) (i : ℕ) :=
  if i=s.anchor then ∑ a∈s.taxa,w a else w i

theorem graft_weight (s : Site) (w : ℕ→ℕ) {A : Finset ℕ} (c:s.clean A) :
    weight w (s.expand A)=weight (s.weights w) A := by
  by_cases a:s.anchor∈A
  · have ed : Disjoint (A.erase s.anchor) s.taxa := by
      exact disjoint_left.mpr fun i hi ti=>(mem_erase.mp hi).1 (c i (mem_erase.mp hi).2 ti)
    have split : s.expand A=A.erase s.anchor ∪ s.taxa := by
      rw [Site.expand,if_pos a]
      ext i;simp [mem_erase];by_cases h:i=s.anchor
      · subst i;simp [s.anchor_mem]
      · simp [h]
    rw [split,weight,weight,sum_union ed,←sum_erase_add _ _ a]
    have rest : (∑ a∈A.erase s.anchor,(s.weights w a:ℚ))=∑ a∈A.erase s.anchor,(w a:ℚ) :=
      sum_congr rfl fun i hi=>by simp [Site.weights,(mem_erase.mp hi).1]
    rw [rest];simp [Site.weights]
  · rw [Site.expand,if_neg a]
    exact sum_congr rfl fun i hi=>by simp [Site.weights,show i≠s.anchor from fun eq=>a (eq ▸ hi)]

theorem graft_score (s : Site) (w : ℕ→ℕ) {u t : Binary} (lu:labels u=s.taxa) (gv:Good t)
    (c:s.clean (labels t)) : colless w (graft s.anchor u t)=
      colless (s.weights w) t + if s.anchor∈labels t then colless w u else 0 := by
  induction t with
  | tip i =>
    by_cases eq:i=s.anchor
    · subst i;simp [graft,labels,colless]
    · simp [graft,labels,colless,eq,Ne.symm eq]
  | fork l r il ir =>
    obtain ⟨gl,gr,d,_⟩:=(fork_good ..).mp gv
    have cl:=s.clean_sub c (show labels l⊆labels (.fork l r) from subset_union_left)
    have cr:=s.clean_sub c (show labels r⊆labels (.fork l r) from subset_union_right)
    simp only [graft,colless,graft_labels s lu,graft_weight s w cl,graft_weight s w cr,il gl cl,ir gr cr,
      labels,mem_union]
    by_cases a:s.anchor∈labels l <;> by_cases b:s.anchor∈labels r
    · exact False.elim (disjoint_left.mp d a b)
    all_goals simp [a,b] <;> ring

end ConditionalColless.Grafting
