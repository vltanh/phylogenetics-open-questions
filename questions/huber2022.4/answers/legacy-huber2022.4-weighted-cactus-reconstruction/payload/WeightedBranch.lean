module
public import Mathlib
@[expose] public section
namespace WeightedSunlet.Branches
variable {α : Type*} [DecidableEq α]

/-- The weight on each node is its entering edge, including the one from the port. -/
inductive Branch (α : Type*) where
  | tip (w : ℝ) (x : α)
  | fork (w : ℝ) (l r : Branch α)
open Branch

def taxa : Branch α → Finset α
  | tip _ x => {x}
  | fork _ l r => taxa l ∪ taxa r

def stem : Branch α → ℝ
  | tip w _ | fork w _ _ => w

def Valid : Branch α → Prop
  | tip w _ => 0<w
  | fork w l r => 0<w ∧ Valid l ∧ Valid r ∧ Disjoint (taxa l) (taxa r)

def shared : Branch α → α → α → ℝ
  | tip w _,_,_ => w
  | fork w l r,x,y => w+
      if x∈taxa l ∧ y∈taxa l then shared l x y
      else if x∈taxa r ∧ y∈taxa r then shared r x y else 0

def arm : Branch α → α → ℝ
  | tip w _,_ => w
  | fork w l r,x => w+if x∈taxa l then arm l x else arm r x

/-- Path length inside the tree between two original leaves. -/
def path : Branch α → α → α → ℝ
  | tip _ _,_,_ => 0
  | fork _ l r,x,y => if x∈taxa l then
       if y∈taxa l then path l x y else arm l x + arm r y
     else if y∈taxa l then arm r x + arm l y else path r x y

theorem shared_positive (T : Branch α) (v : Valid T) (x y : α) : 0<shared T x y := by
  induction T with
  | tip=>exact v
  | fork w l r il ir=>
    obtain ⟨p,l',r',_⟩:=v
    simp only [shared];split_ifs <;> linarith [il l',ir r']

theorem lower_stem (T : Branch α) (v : Valid T) (x y : α) : stem T ≤ shared T x y := by
  cases T with
  | tip=>exact le_rfl
  | fork w l r=>simp only [stem,shared];split_ifs <;>
                   linarith [shared_positive l v.2.1 x y,shared_positive r v.2.2.1 x y]

theorem shared_eq (T : Branch α) (v : Valid T) (x : α) (hx : x∈taxa T) (y : α) (hy : y∈taxa T) :
    2*shared T x y=arm T x+arm T y-path T x y := by
  induction T with
  | tip=>simp [shared,arm,path];ring
  | fork w l r il ir=>
    obtain ⟨_,vl,vr,dis⟩:=v
    have dd:=Finset.disjoint_left.mp dis
    simp only [taxa,Finset.mem_union] at hx hy
    by_cases xl:x∈taxa l <;> by_cases yl:y∈taxa l
    · simpa [shared,arm,path,xl,yl] using (show 2*(w+shared l x y)=
          (w+arm l x)+(w+arm l y)-path l x y by linarith [il vl xl yl])
    · have yr:=hy.resolve_left yl;have xr:=dd xl
      simp [shared,arm,path,xl,yl,xr,yr];ring
    · have xr:=hx.resolve_left xl;have yr:=dd yl
      simp [shared,arm,path,xl,yl,xr,yr];ring
    · have xr:=hx.resolve_left xl;have yr:=hy.resolve_left yl
      simpa [shared,arm,path,xl,yl,xr,yr] using (show 2*(w+shared r x y)=
          (w+arm r x)+(w+arm r y)-path r x y by linarith [ir vr xr yr])

theorem nonempty (T : Branch α) : (taxa T).Nonempty := by
  induction T with
  | tip=>exact Finset.singleton_nonempty _
  | fork l r _ il _=>exact il.mono Finset.subset_union_left

inductive Iso : Branch α → Branch α → Prop
  | tip (w : ℝ) (x : α) : Iso (.tip w x) (.tip w x)
  | straight {w l r a b} : Iso l a → Iso r b → Iso (.fork w l r) (.fork w a b)
  | flipped {w l r a b} : Iso l b → Iso r a → Iso (.fork w l r) (.fork w a b)

def Same (A B : Branch α) := taxa A=taxa B ∧
  ∀x∈taxa A,∀y∈taxa A,shared A x y=shared B x y

private theorem above {w : ℝ} {a b : Branch α} (v : Valid (fork w a b))
    {x y : α} (xl : x∈taxa a) : w<shared (fork w a b) x y ↔ y∈taxa a := by
  have xr:=Finset.disjoint_left.mp v.2.2.2 xl
  by_cases yl:y∈taxa a <;> simp [shared,xl,xr,yl,shared_positive a v.2.1 x y]

private theorem swap_shared {w : ℝ} {a b : Branch α} (v : Valid (fork w a b)) (x y:α) :
    shared (fork w a b) x y=shared (fork w b a) x y := by
  have dd:=Finset.disjoint_left.mp v.2.2.2
  by_cases h:x∈taxa a ∧ y∈taxa a
  · simp [shared,h,dd h.1]
  · simp [shared,h]

private theorem split_sep {w : ℝ} {l r : Branch α} (v : Valid (fork w l r)) :
    ∃x∈taxa (fork w l r),∃y∈taxa (fork w l r),shared (fork w l r) x y=w := by
  obtain ⟨x,hx⟩:=nonempty l;obtain ⟨y,hy⟩:=nonempty r
  exact ⟨x,Finset.mem_union_left _ hx,y,Finset.mem_union_right _ hy,
    by simp [shared,hx,hy,Finset.disjoint_left.mp v.2.2.2 hx,Finset.disjoint_right.mp v.2.2.2 hy]⟩

private theorem align {w:ℝ} {a b c d:Branch α} (ab:Valid (fork w a b)) (cd:Valid (fork w c d))
    (same:Same (fork w a b) (fork w c d)) {x:α} (ax:x∈taxa a) (cx:x∈taxa c) :
    Same a c ∧ Same b d := by
  have sets : taxa a ∪ taxa b=taxa c ∪ taxa d:=same.1
  have ac : taxa a=taxa c := by
    ext y
    by_cases hy:y∈taxa a ∪ taxa b
    · exact (above ab ax).symm.trans (((same.2 x (Finset.mem_union_left _ ax) y hy) ▸ (above cd cx)))
    · have hy':y∉taxa c ∪ taxa d:=sets ▸ hy
      simp only [Finset.mem_union,not_or] at hy hy';simp [hy.1,hy'.1]
  have bd : taxa b=taxa d := by
    ext y
    have u:=Finset.ext_iff.mp sets y
    have d1 : y∈taxa a → y∉taxa b :=fun h=>Finset.disjoint_left.mp ab.2.2.2 h
    have d2 : y∈taxa c → y∉taxa d :=fun h=>Finset.disjoint_left.mp cd.2.2.2 h
    simp only [Finset.mem_union,ac] at u d1;tauto
  constructor
  · refine ⟨ac,?_⟩;intro i hi j hj
    have q:=same.2 i (Finset.mem_union_left _ hi) j (Finset.mem_union_left _ hj)
    simpa [shared,hi,hj,ac ▸ hi,ac ▸ hj] using q
  · refine ⟨bd,?_⟩;intro i hi j hj
    have q:=same.2 i (Finset.mem_union_right _ hi) j (Finset.mem_union_right _ hj)
    have ni:=Finset.disjoint_right.mp ab.2.2.2 hi
    simpa [shared,hi,hj,bd ▸ hi,bd ▸ hj,ni,ac ▸ ni] using q

private theorem no_singleton {a b:Branch α} {x:α} (dis:Disjoint (taxa a) (taxa b))
    (e:taxa a ∪ taxa b={x}) : False := by
  obtain ⟨i,hi⟩:=nonempty a;obtain ⟨j,hj⟩:=nonempty b
  have i':i=x:=Finset.mem_singleton.mp (e ▸ Finset.mem_union_left _ hi)
  have j':j=x:=Finset.mem_singleton.mp (e ▸ Finset.mem_union_right _ hj)
  exact Finset.disjoint_left.mp dis hi (i'.trans j'.symm ▸ hj)

theorem iso_of_same (A B : Branch α) (va:Valid A) (vb:Valid B) (obs:Same A B) : Iso A B := by
  induction A generalizing B with
  | tip w x=>cases B with
    | tip k y=>
      have e:x=y:=Finset.singleton_inj.mp obs.1
      subst y
      have q:w=k:=obs.2 x (Finset.mem_singleton_self _) x (Finset.mem_singleton_self _)
      subst k;exact .tip ..
    | fork k l r=>exact (no_singleton vb.2.2.2 obs.1.symm).elim
  | fork w a b ia ib=>cases B with
    | tip k y=>exact (no_singleton va.2.2.2 obs.1).elim
    | fork k c d=>
      obtain ⟨x,hx,y,hy,z⟩:=split_sep va
      obtain ⟨u,hu,v,hv,q⟩:=split_sep vb
      have e1:=lower_stem _ vb x y;have e2:=lower_stem _ va u v
      rw [←obs.2 x hx y hy,z] at e1
      rw [obs.2 u (obs.1 ▸ hu) v (obs.1 ▸ hv),q] at e2
      have e:w=k:=le_antisymm e2 e1;subst k
      obtain ⟨i,hi⟩:=nonempty a
      have k':i∈taxa (fork w c d):=by rw [←obs.1];exact Finset.mem_union_left _ hi
      rcases Finset.mem_union.mp k' with h|h
      · obtain ⟨s,t⟩:=align va vb obs hi h
        exact .straight (ia _ va.2.1 vb.2.1 s) (ib _ va.2.2.1 vb.2.2.1 t)
      · have vb':Valid (fork w d c):=⟨vb.1,vb.2.2.1,vb.2.1,vb.2.2.2.symm⟩
        have obs':Same (fork w a b) (fork w d c):=⟨obs.1.trans (Finset.union_comm ..),
          fun x hx y hy=>(obs.2 x hx y hy).trans (swap_shared vb x y)⟩
        obtain ⟨s,t⟩:=align va vb' obs' hi h
        exact .flipped (ia _ va.2.1 vb.2.2.1 s) (ib _ va.2.2.1 vb.2.1 t)

/-- Positive stem, all original labelled leaves, and all pair paths uniquely
identify the full attached weighted binary tree up to daughter exchange. -/
theorem augmented_tree_unique (A B:Branch α) (va:Valid A) (vb:Valid B) (set:taxa A=taxa B)
    (arms:∀x∈taxa A,arm A x=arm B x)
    (paths:∀x∈taxa A,∀y∈taxa A,path A x y=path B x y) : Iso A B := by
  refine iso_of_same A B va vb ⟨set,?_⟩
  intro x hx y hy
  have a:=shared_eq A va x hx y hy;have b:=shared_eq B vb x (set ▸ hx) y (set ▸ hy)
  rw [arms x hx,arms y hy,paths x hx y hy] at a;linarith
theorem path_self (T:Branch α) (x:α) : path T x x=0 := by
  induction T with
  | tip=>rfl
  | fork w l r il ir=>by_cases h:x∈taxa l <;> simp [path,h,il,ir]

theorem augmented_tree_unique_offdiag (A B:Branch α) (va:Valid A) (vb:Valid B)
    (set:taxa A=taxa B) (arms:∀x∈taxa A,arm A x=arm B x)
    (paths:∀x∈taxa A,∀y∈taxa A,x≠y → path A x y=path B x y) : Iso A B := by
  apply augmented_tree_unique A B va vb set arms
  intro x hx y hy
  by_cases e:x=y
  · subst y;rw [path_self,path_self]
  · exact paths x hx y hy e
end WeightedSunlet.Branches
