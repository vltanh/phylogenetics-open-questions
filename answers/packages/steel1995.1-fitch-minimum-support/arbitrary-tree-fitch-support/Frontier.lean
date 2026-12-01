module
public import CappedProfiles

@[expose] public section
namespace FitchExtremum.Profiles
open Finset

/-- The easier profile can replace every plan of the harder profile by a
plan of no larger support cost and no larger canonical message size. -/
def Easier {r:ℕ} (p q:Profile r) : Prop :=
  ∀ i : Fin r, 0 < q i → ∃ j : Fin r, (j ≤ i) ∧ 0 < p j ∧ p j ≤ q i

instance {r} (p q:Profile r) : Decidable (Easier p q) := by unfold Easier; infer_instance

theorem Easier.refl {r} (p:Profile r) : Easier p p := fun i h=>⟨i,le_rfl,h,le_rfl⟩

theorem Easier.trans {r} {p q s:Profile r} (pq:Easier p q) (qs:Easier q s) : Easier p s := by
  intro i hs
  obtain ⟨a,ai,ha,less⟩ := qs i hs
  obtain ⟨b,ba,hb,small⟩ := pq a ha
  exact ⟨b,ba.trans ai,hb,small.trans less⟩

def EasierPlan (r:ℕ) (t s:Shape) := ∀ v k,Plan r s v k →
  ∃u j,Plan r t u j ∧ u≤v ∧ j≤k

theorem easier_iff {r} (hr:0<r) (l s:Shape) :
    Easier (profile r l) (profile r s) ↔ EasierPlan r l s := by
  constructor
  · intro easy v k pl
    obtain ⟨a,ak,va⟩ := (profile_rep r hr s).2 _ _ pl
    obtain ⟨i,hi,rfl,rfl⟩ := (mem_entries ..).mp va
    obtain ⟨j,ji,hj,cost⟩ := easy i hi
    have real := (profile_rep r hr l).1 _ _ ((mem_entries ..).mpr ⟨j,hj,rfl,rfl⟩)
    exact ⟨_,_,real,Nat.add_le_add_right ji 1,cost.trans ak⟩
  · intro easy i hi
    have real := (profile_rep r hr s).1 _ _ ((mem_entries ..).mpr ⟨i,hi,rfl,rfl⟩)
    obtain ⟨u,k,pl,ui,kk⟩ := easy _ _ real
    obtain ⟨j,jk,uj⟩ := (profile_rep r hr l).2 _ _ pl
    obtain ⟨a,ha,rfl,rfl⟩ := (mem_entries ..).mp uj
    exact ⟨a,by omega,ha,jk.trans kk⟩

private theorem fork_easier {r} {l s L S:Shape} (hl:EasierPlan r l L) (hs:EasierPlan r s S) :
    EasierPlan r (.fork l s) (.fork L S) := by
  intro v k plan
  cases plan with
  | left p cap =>
    obtain ⟨u,j,valid,le,low⟩ := hl _ _ p
    exact ⟨_,_,.left valid (by omega),by omega,low⟩
  | right p cap =>
    obtain ⟨u,j,valid,le,low⟩ := hs _ _ p
    exact ⟨_,_,.right valid (by omega),by omega,low⟩
  | both p q =>
    obtain ⟨u,j,px,ua,ja⟩ := hl _ _ p
    obtain ⟨v,k,py,vb,kb⟩ := hs _ _ q
    exact ⟨_,_,.both px py,by omega,by omega⟩

theorem easier_combine {r i j:ℕ} (hr:0<r) {p P q Q:Profile r}
    (hp:p∈table r i) (hP:P∈table r i) (hq:q∈table r j) (hQ:Q∈table r j)
    (ep:Easier p P) (eq:Easier q Q) : Easier (combine p q) (combine P Q) := by
  obtain ⟨l,_,rfl⟩ := (table_iff ..).mp hp
  obtain ⟨L,_,rfl⟩ := (table_iff ..).mp hP
  obtain ⟨s,_,rfl⟩ := (table_iff ..).mp hq
  obtain ⟨S,_,rfl⟩ := (table_iff ..).mp hQ
  exact (easier_iff hr (.fork l s) (.fork L S)).mpr
    (fork_easier ((easier_iff hr _ _).mp ep) ((easier_iff hr _ _).mp eq))

def frontier {r} (P:Finset (Profile r)) : Finset (Profile r) :=
  P.filter (fun p=>∀q∈P,Easier p q → Easier q p)

theorem to_frontier {r} (P:Finset (Profile r)) (p:Profile r) (hp:p∈P) :
    ∃q∈frontier P,Easier p q := by
  let above:=P.filter (fun q=>Easier p q)
  let down (q:Profile r):=P.filter (fun s=>Easier s q)
  have ha:above.Nonempty := ⟨p,mem_filter.mpr ⟨hp,Easier.refl p⟩⟩
  obtain ⟨q,hq,best⟩ := above.exists_max_image (fun q=>(down q).card) ha
  obtain ⟨qP,pq⟩ := mem_filter.mp hq
  refine ⟨q,mem_filter.mpr ⟨qP,?_⟩,pq⟩
  intro s sP qs
  by_contra no
  have sub : down q ⊆ down s := by
    intro x hx; obtain ⟨xp,xq⟩ := mem_filter.mp hx; exact mem_filter.mpr ⟨xp,xq.trans qs⟩
  have notsub : ¬down s⊆down q := by
    intro rev; exact no (mem_filter.mp (rev (mem_filter.mpr ⟨sP,Easier.refl s⟩))).2
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq=>notsub (le_of_eq eq.symm)⟩)
  have ge := best s (mem_filter.mpr ⟨sP,pq.trans qs⟩)
  omega

def frontTable (r:ℕ) : (n:ℕ)→Finset (Profile r)
  | 0=>∅
  | 1=>{profile r .tip}
  | n+2 => frontier ((antidiagonal n).attach.biUnion (fun z=>
      ((frontTable r (z.val.1+1)).product (frontTable r (z.val.2+1))).image (fun pq=>combine pq.1 pq.2)))
termination_by n=>n
decreasing_by all_goals have s:=Finset.mem_antidiagonal.mp z.property; omega

/-- Pruning may remove a profile, but a realizable harder profile survives
at the very same leaf order. This remains true with pruning at every merge. -/
theorem frontTable_exact (r n:ℕ) (hr:0<r) :
    frontTable r n⊆table r n ∧ ∀p∈table r n,∃q∈frontTable r n,Easier p q := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [frontTable,table]
    | succ n =>
      cases n with
      | zero => simp [frontTable,table,Easier.refl]
      | succ n =>
        rw [frontTable,table]
        constructor
        · intro p hp
          obtain ⟨z,hz,hp⟩ := mem_biUnion.mp (mem_filter.mp hp).1
          obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hp
          have eq:=Finset.mem_antidiagonal.mp z.property
          obtain ⟨ha,hb⟩ := mem_product.mp hab
          have ca := (ih (z.val.1+1) (by omega)).1 ha
          have cb := (ih (z.val.2+1) (by omega)).1 hb
          exact mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ca,cb⟩,rfl⟩⟩
        · intro p hp
          obtain ⟨z,hz,hp⟩ := mem_biUnion.mp hp
          obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hp
          have eq:=Finset.mem_antidiagonal.mp z.property
          obtain ⟨ha,hb⟩ := mem_product.mp hab
          have ia := ih (z.val.1+1) (by omega)
          have ib := ih (z.val.2+1) (by omega)
          obtain ⟨A,hA,ea⟩ := ia.2 _ ha
          obtain ⟨B,hB,eb⟩ := ib.2 _ hb
          have harder := easier_combine hr ha (ia.1 hA) hb (ib.1 hB) ea eb
          let pool := (antidiagonal n).attach.biUnion (fun z=> ((frontTable r (z.val.1+1)).product (frontTable r (z.val.2+1))).image (fun pq=>combine pq.1 pq.2))
          obtain ⟨q,hq,qq⟩ := to_frontier pool (combine A B) (mem_biUnion.mpr
            ⟨z,hz,mem_image.mpr ⟨(A,B),mem_product.mpr ⟨hA,hB⟩,rfl⟩⟩)
          exact ⟨q,hq,harder.trans qq⟩

variable {α:Type*} [Fintype α]

theorem frontier_extremum (a:α) (n:ℕ) (hn:0<n) :
    (frontTable (Fintype.card α) n).sup (fun p=>p (first a))=extremum a n := by
  classical
  have hr := Fintype.card_pos_iff.mpr (show Nonempty α from ⟨a⟩)
  obtain ⟨sub,full⟩ := frontTable_exact _ n hr
  apply le_antisymm
  · exact Finset.sup_mono sub
  · obtain ⟨p,hp,top⟩ := sup_mem_of_nonempty (f:=fun p=>p (first a)) (table_nonempty (Fintype.card α) n hn)
    obtain ⟨q,hq,easy⟩ := full p hp
    obtain ⟨t,_,eq⟩ := (table_iff ..).mp (sub hq)
    have single : ∃k,Plan (Fintype.card α) t 1 k := by
      obtain ⟨k,_,pl⟩ := (singleton_iff a t (count a (constant a t))).mp
        ⟨constant a t,message_constant a t,le_rfl⟩
      exact ⟨k,pl⟩
    obtain ⟨k,pl⟩ := single
    obtain ⟨j,_,ent⟩ := (profile_rep _ hr t).2 _ _ pl
    obtain ⟨i,hi,sz,_⟩ := (mem_entries ..).mp ent
    have zi : i=first a := Fin.ext (by change i.val=0;omega)
    rw [eq,zi] at hi
    obtain ⟨w,wle,_,less⟩ := easy (first a) hi
    have zw : w=first a := Fin.ext (by change w.val=0;change w.val≤0 at wle;omega)
    rw [zw] at less
    change (table _ n).sup _≤_
    rw [←top]
    exact less.trans (Finset.le_sup (f:=fun p=>p (first a)) hq)


theorem cap_dominance (r : ℕ) (l s : Shape) :
    Easier (cap r l) (cap r s) ↔ ∀i,cap r l i ≤ cap r s i := by
  constructor
  · intro easy i
    obtain ⟨j,ji,_,low⟩:=easy i (cap_pos r s i)
    exact (cap_antitone r l ji).trans low
  · exact fun h i _=>⟨i,le_rfl,cap_pos r l i,h i⟩

theorem capCombine_mono {r:ℕ} {p q P Q:Profile r}
    (pl:∀i,p i ≤ P i) (qr:∀i,q i ≤ Q i) : ∀i,capCombine p q i ≤ capCombine P Q i := by
  intro i
  apply le_min'
  intro v hv
  rcases mem_union.mp hv with un|both
  · rcases mem_union.mp un with l|s
    · obtain ⟨j,hj,rfl⟩:=mem_image.mp l
      exact (min'_le _ _ (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨j,hj,rfl⟩)))).trans (pl j)
    · obtain ⟨j,hj,rfl⟩:=mem_image.mp s
      exact (min'_le _ _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j,hj,rfl⟩)))).trans (qr j)
  · obtain ⟨⟨j,k⟩,hk,rfl⟩:=mem_image.mp both
    exact (min'_le _ _ (mem_union_right _ (mem_image.mpr ⟨(j,k),hk,rfl⟩))).trans (Nat.add_le_add (pl j) (qr k))

theorem easier_cap_combine {r i j:ℕ} (_hr:0<r) {p P q Q:Profile r}
    (hp:p∈capTable r i) (hP:P∈capTable r i) (hq:q∈capTable r j) (hQ:Q∈capTable r j)
    (ep:Easier p P) (eq:Easier q Q) : Easier (capCombine p q) (capCombine P Q) := by
  obtain ⟨l,_,rfl⟩ := (cap_table_iff ..).mp hp
  obtain ⟨L,_,rfl⟩ := (cap_table_iff ..).mp hP
  obtain ⟨s,_,rfl⟩ := (cap_table_iff ..).mp hq
  obtain ⟨S,_,rfl⟩ := (cap_table_iff ..).mp hQ
  rw [←cap_fork,←cap_fork,cap_dominance]
  simpa only [cap_fork] using capCombine_mono ((cap_dominance ..).mp ep) ((cap_dominance ..).mp eq)

def capFrontTable (r:ℕ) : (n:ℕ)→Finset (Profile r)
  | 0=>∅
  | 1=>{cap r .tip}
  | n+2 => frontier ((antidiagonal n).attach.biUnion (fun z=>
      ((capFrontTable r (z.val.1+1)).product (capFrontTable r (z.val.2+1))).image (fun pq=>capCombine pq.1 pq.2)))
termination_by n=>n
decreasing_by all_goals have s:=Finset.mem_antidiagonal.mp z.property; omega

/-- Pruning may remove a profile, but a realizable harder profile survives
at the very same leaf order. This remains true with pruning at every merge. -/
theorem cap_front_exact (r n:ℕ) (hr:0<r) :
    capFrontTable r n⊆capTable r n ∧ ∀p∈capTable r n,∃q∈capFrontTable r n,Easier p q := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [capFrontTable,capTable]
    | succ n =>
      cases n with
      | zero => simp [capFrontTable,capTable,Easier.refl]
      | succ n =>
        rw [capFrontTable,capTable]
        constructor
        · intro p hp
          obtain ⟨z,hz,hp⟩ := mem_biUnion.mp (mem_filter.mp hp).1
          obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hp
          have eq:=Finset.mem_antidiagonal.mp z.property
          obtain ⟨ha,hb⟩ := mem_product.mp hab
          have ca := (ih (z.val.1+1) (by omega)).1 ha
          have cb := (ih (z.val.2+1) (by omega)).1 hb
          exact mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ca,cb⟩,rfl⟩⟩
        · intro p hp
          obtain ⟨z,hz,hp⟩ := mem_biUnion.mp hp
          obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hp
          have eq:=Finset.mem_antidiagonal.mp z.property
          obtain ⟨ha,hb⟩ := mem_product.mp hab
          have ia := ih (z.val.1+1) (by omega)
          have ib := ih (z.val.2+1) (by omega)
          obtain ⟨A,hA,ea⟩ := ia.2 _ ha
          obtain ⟨B,hB,eb⟩ := ib.2 _ hb
          have harder := easier_cap_combine hr ha (ia.1 hA) hb (ib.1 hB) ea eb
          let pool := (antidiagonal n).attach.biUnion (fun z=> ((capFrontTable r (z.val.1+1)).product (capFrontTable r (z.val.2+1))).image (fun pq=>capCombine pq.1 pq.2))
          obtain ⟨q,hq,qq⟩ := to_frontier pool (capCombine A B) (mem_biUnion.mpr
            ⟨z,hz,mem_image.mpr ⟨(A,B),mem_product.mpr ⟨hA,hB⟩,rfl⟩⟩)
          exact ⟨q,hq,harder.trans qq⟩


theorem cap_front_extremum (a:α) (n:ℕ) (hn:0<n) :
    (capFrontTable (Fintype.card α) n).sup (fun p=>p (first a))=extremum a n := by
  have hr:=Fintype.card_pos_iff.mpr (show Nonempty α from ⟨a⟩)
  obtain ⟨sub,full⟩:=cap_front_exact _ n hr
  rw [←cap_extremum]
  apply le_antisymm (Finset.sup_mono sub)
  have ne : (capTable (Fintype.card α) n).Nonempty := by
    rw [cap_table_image]; exact (table_nonempty _ _ hn).image _
  obtain ⟨p,hp,top⟩:=sup_mem_of_nonempty (f:=fun p=>p (first a)) ne
  obtain ⟨q,hq,hard⟩:=full p hp
  obtain ⟨u,_,rfl⟩:=(cap_table_iff ..).mp hp
  obtain ⟨v,_,rfl⟩:=(cap_table_iff ..).mp (sub hq)
  rw [←top]
  exact ((cap_dominance ..).mp hard (first a)).trans (Finset.le_sup (f:=fun p=>p (first a)) hq)

end FitchExtremum.Profiles
