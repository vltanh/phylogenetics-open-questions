module
public import SupportPlans
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section
namespace FitchExtremum.Profiles
open Finset

/-- Coordinate i represents a canonical root message of size i+1. The
sentinel 0 denotes absence; every genuine support size is strictly positive. -/
abbrev Profile (r : ℕ) := Fin r→ℕ
abbrev Pairs := Finset (ℕ×ℕ)

def costs (S : Pairs) (u : ℕ) := (S.filter (fun z=>z.1=u)).image Prod.snd

@[simp] theorem mem_costs (S:Pairs) (u k:ℕ) : k∈costs S u ↔ (u,k)∈S := by
  constructor
  · rintro h; obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    obtain ⟨m,e⟩ := mem_filter.mp hab
    change a=u at e; subst a; exact m
  · intro h; exact mem_image.mpr ⟨(u,k),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

def pack (r:ℕ) (S:Pairs) : Profile r := fun i=>
  if p:(costs S (i.val+1)).Nonempty then (costs S (i.val+1)).min' p else 0

def entries {r:ℕ} (p:Profile r) : Pairs :=
  (univ.filter (fun i=>0<p i)).image (fun i=>(i.val+1,p i))

theorem mem_entries {r:ℕ} (p:Profile r) (u k:ℕ) :
    (u,k)∈entries p ↔ ∃i:Fin r, 0<p i ∧ i.val+1=u ∧ p i=k := by
  simp [entries]

def one (r:ℕ) (S:Pairs) := (S.filter (fun z=>z.1<r)).image (fun z=>(z.1+1,z.2))
def two (r:ℕ) (S T:Pairs) := (S.product T).image
  (fun z=>(max 1 (z.1.1+z.2.1-r),z.1.2+z.2.2))

def combine {r:ℕ} (p q:Profile r) : Profile r :=
  pack r (one r (entries p) ∪ one r (entries q) ∪ two r (entries p) (entries q))

def profile (r:ℕ) : Shape→Profile r
  | .tip => pack r {(1,1)}
  | .fork l s => combine (profile r l) (profile r s)

def Represents (r:ℕ) (t:Shape) (S:Pairs) :=
  (∀u k,(u,k)∈S → Plan r t u k) ∧
  (∀u k, Plan r t u k → ∃j≤k,(u,j)∈S)

private theorem pack_rep {r:ℕ} (hr:0<r) {t:Shape} {S:Pairs} (rep:Represents r t S) :
    Represents r t (entries (pack r S)) := by
  constructor
  · intro u k mem
    obtain ⟨i,hp,rfl,rfl⟩ := (mem_entries ..).mp mem
    unfold pack at hp ⊢
    split_ifs at hp ⊢ with h
    · exact rep.1 _ _ ((mem_costs ..).mp (min'_mem _ _))
    · omega
  · intro u k valid
    obtain ⟨j,jk,uj⟩ := rep.2 u k valid
    obtain ⟨up,ur,_⟩ := valid.bounds hr
    let i : Fin r:=⟨u-1,by omega⟩
    have e:i.val+1=u := by simp [i]; omega
    have jmem : j∈costs S (i.val+1) := (mem_costs ..).mpr (e ▸ uj)
    let pos : (costs S (i.val+1)).Nonempty := ⟨j,jmem⟩
    have eq : pack r S i=(costs S (i.val+1)).min' pos := by simp [pack,pos]
    have lo := Finset.min'_le _ j jmem
    have good := rep.1 _ _ ((mem_costs ..).mp (min'_mem _ pos))
    exact ⟨pack r S i,eq ▸ lo.trans jk,(mem_entries ..).mpr
      ⟨i,eq ▸ (good.bounds hr).2.2.1,e,rfl⟩⟩

private theorem combine_rep {r:ℕ} {l s:Shape} {S T:Pairs}
    (hl:Represents r l S) (hs:Represents r s T) :
    Represents r (.fork l s) ((one r S ∪ one r T) ∪ two r S T) := by
  constructor
  · intro u k mem
    rcases mem_union.mp mem with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨⟨v,c⟩,hc,eq⟩ := mem_image.mp h
        obtain ⟨hv,cap⟩ := mem_filter.mp hc
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact .left (hl.1 _ _ hv) cap
      · obtain ⟨⟨v,c⟩,hc,eq⟩ := mem_image.mp h
        obtain ⟨hv,cap⟩ := mem_filter.mp hc
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact .right (hs.1 _ _ hv) cap
    · obtain ⟨⟨⟨a,i⟩,⟨b,j⟩⟩,hab,eq⟩ := mem_image.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .both (hl.1 _ _ ha) (hs.1 _ _ hb)
  · intro u k valid
    cases valid with
    | left p cap =>
      obtain ⟨j,le,hj⟩ := hl.2 _ _ p
      exact ⟨j,le,mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨hj,cap⟩,rfl⟩))⟩
    | right p cap =>
      obtain ⟨j,le,hj⟩ := hs.2 _ _ p
      exact ⟨j,le,mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨hj,cap⟩,rfl⟩))⟩
    | @both _ _ u v c d pl pr =>
      obtain ⟨i,il,hi⟩ := hl.2 _ _ pl
      obtain ⟨j,jr,hj⟩ := hs.2 _ _ pr
      exact ⟨i+j,Nat.add_le_add il jr,mem_union_right _ (mem_image.mpr ⟨((u,i),(v,j)),mem_product.mpr ⟨hi,hj⟩,rfl⟩)⟩

/-- All stored entries are actual plans. Every plan is dominated by the
entry of exactly the same canonical root size. -/
theorem profile_rep (r:ℕ) (hr:0<r) (t:Shape) : Represents r t (entries (profile r t)) := by
  induction t with
  | tip =>
    apply pack_rep hr
    constructor
    · intro u k hk; obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp hk); exact .tip
    · intro u k hk; cases hk; exact ⟨1,le_rfl,mem_singleton_self _⟩
  | fork l s hl hs => exact pack_rep hr (combine_rep hl hs)

theorem entry_leaves (r:ℕ) (hr:0<r) (t:Shape) (i:Fin r) : profile r t i≤leaves t := by
  by_cases h:0<profile r t i
  · have hin := (mem_entries (profile r t) (i.val+1) (profile r t i)).mpr ⟨i,h,rfl,rfl⟩
    exact ((profile_rep r hr t).1 _ _ hin).bounds hr |>.2.2.2
  · omega

/-- Deduplicated profiles for all nonempty rooted binary tree orders. -/
def table (r:ℕ) : (n:ℕ)→Finset (Profile r)
  | 0 => ∅
  | 1 => {profile r .tip}
  | n+2 => (antidiagonal n).attach.biUnion (fun z=>
    ((table r (z.val.1+1)).product (table r (z.val.2+1))).image (fun pq=>combine pq.1 pq.2))
termination_by n=>n
decreasing_by all_goals have s:=Finset.mem_antidiagonal.mp z.property; omega

theorem table_iff (r n:ℕ) (p:Profile r) :
    p∈table r n ↔ ∃t:Shape,leaves t=n ∧ profile r t=p := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    cases n with
    | zero =>
      rw [table]; simp only [notMem_empty,false_iff,not_exists]
      intro t ⟨sz,_⟩; have := leaves_pos t; omega
    | succ n =>
      cases n with
      | zero =>
        rw [table,mem_singleton]
        constructor
        · rintro rfl; exact ⟨.tip,rfl,rfl⟩
        · rintro ⟨t,sz,rfl⟩; cases t with
          | tip => rfl
          | fork l s => have := leaves_pos l; have := leaves_pos s; simp only [leaves] at sz; omega
      | succ n =>
        rw [table]
        constructor
        · intro mem
          obtain ⟨z,_,hz⟩ := mem_biUnion.mp mem
          obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hz
          have eq:=Finset.mem_antidiagonal.mp z.property
          obtain ⟨hp,hq⟩ := mem_product.mp hpq
          obtain ⟨l,ls,rfl⟩ := (ih _ (by omega) _).mp hp
          obtain ⟨t,ts,rfl⟩ := (ih _ (by omega) _).mp hq
          exact ⟨.fork l t,by simp only [leaves,ls,ts]; omega,rfl⟩
        · rintro ⟨t,sz,rfl⟩
          cases t with
          | tip => simp [leaves] at sz
          | fork l s =>
            have pl := leaves_pos l
            have ps := leaves_pos s
            simp only [leaves] at sz
            let z : ↥(antidiagonal n) := ⟨(leaves l-1,leaves s-1),Finset.mem_antidiagonal.mpr (by dsimp;omega)⟩
            apply mem_biUnion.mpr
            refine ⟨z,mem_attach _ _,mem_image.mpr ⟨(profile r l,profile r s),mem_product.mpr ⟨?_,?_⟩,rfl⟩⟩
            · exact (ih _ (by dsimp [z];omega) _).mpr ⟨l,by dsimp[z];omega,rfl⟩
            · exact (ih _ (by dsimp [z];omega) _).mpr ⟨s,by dsimp[z];omega,rfl⟩

theorem table_bound (r n:ℕ) : (table r n).card≤(n+1)^r := by
  let encode (p:↥(table r n)) (i:Fin r) : Fin (n+1) :=
    ⟨p.val i,by
      obtain ⟨t,sz,eq⟩ := (table_iff ..).mp p.property
      have := entry_leaves r (Nat.zero_lt_of_lt i.isLt) t i
      rw [eq,sz] at this;omega⟩
  have hi : Function.Injective encode := by
    intro p q eq; apply Subtype.ext; funext i; exact congrArg Fin.val (congrFun eq i)
  have h := Fintype.card_le_of_injective encode hi
  simpa using h

def broom : ℕ→Shape
  | 0 => .tip
  | n+1 => .fork .tip (broom n)

@[simp] theorem leaves_broom (n:ℕ) : leaves (broom n)=n+1 := by
  induction n with | zero=>rfl | succ n ih=>simp [broom,leaves,ih];omega

theorem table_nonempty (r n:ℕ) (hn:0<n) : (table r n).Nonempty := by
  exact ⟨_,(table_iff ..).mpr ⟨broom (n-1),by rw [leaves_broom];omega,rfl⟩⟩

theorem singleton_plan (r:ℕ) (hr:0<r) (t:Shape) : Plan r t 1 (leaves t) := by
  induction t with
  | tip => exact .tip
  | fork l s il ir =>
    have el : max 1 (1+1-r)=1 := by omega
    simpa only [el,leaves] using Plan.both il ir

variable {α:Type*} [Fintype α] [DecidableEq α]

def first (a:α) := (⟨0,Fintype.card_pos_iff.mpr ⟨a⟩⟩ : Fin (Fintype.card α))

def minimumSupport (a:α) (t:Shape) := profile (Fintype.card α) t (first a)

omit [DecidableEq α] in
theorem singleton_coordinate (a:α) {t:Shape} {k:ℕ} (pl:Plan (Fintype.card α) t 1 k) :
    0<minimumSupport a t ∧ minimumSupport a t≤k := by
  have hr := Fintype.card_pos_iff.mpr (show Nonempty α from ⟨a⟩)
  obtain ⟨j,le,m⟩ := (profile_rep _ hr t).2 _ _ pl
  obtain ⟨i,hp,eq,rfl⟩ := (mem_entries ..).mp m
  have hi:i=first a := Fin.ext (by change i.val=0;omega)
  subst i
  exact ⟨hp,le⟩

theorem minimum_attained (a:α) (t:Shape) :
    ∃c:Coloring α t,message c={a} ∧ count a c=minimumSupport a t := by
  have hr:=Fintype.card_pos_iff.mpr (show Nonempty α from ⟨a⟩)
  have hp := (singleton_coordinate a (singleton_plan _ hr t)).1
  have pm : (1,minimumSupport a t)∈entries (profile (Fintype.card α) t) :=
    (mem_entries ..).mpr ⟨first a,hp,rfl,rfl⟩
  exact realize a ((profile_rep _ hr t).1 _ _ pm) {a} (mem_singleton_self _) (card_singleton _)

theorem minimum_le (a:α) (t:Shape) (c:Coloring α t) (eq:message c={a}) :
    minimumSupport a t≤count a c := by
  obtain ⟨k,le,pl⟩ := (singleton_iff a t (count a c)).mp ⟨c,eq,le_rfl⟩
  exact (singleton_coordinate a pl).2.trans le

def extremum (a:α) (n:ℕ) := (table (Fintype.card α) n).sup (fun p=>p (first a))

/-- Each n-leaf shape admits a singleton-root coloring within the computed
budget. One such shape attains it, and every singleton-root coloring on
that extremal shape uses at least the computed number of target leaves. -/
theorem sharp_extremum (a:α) (n:ℕ) (hn:0<n) :
    (∀u:Shape,leaves u=n → ∃c:Coloring α u,message c={a} ∧ count a c≤extremum a n) ∧
    ∃t:Shape,leaves t=n ∧ (∃c:Coloring α t,message c={a} ∧ count a c=extremum a n) ∧
      ∀c:Coloring α t,message c={a} → extremum a n≤count a c := by
  constructor
  · intro u eu
    obtain ⟨c,msg,atmin⟩ := minimum_attained a u
    exact ⟨c,msg,atmin.le.trans (Finset.le_sup (f:=fun p=>p (first a)) ((table_iff ..).mpr ⟨u,eu,rfl⟩))⟩
  · obtain ⟨p,hp,high⟩ := sup_mem_of_nonempty (f:=fun p=>p (first a)) (table_nonempty (Fintype.card α) n hn)
    obtain ⟨t,sz,rfl⟩ := (table_iff ..).mp hp
    have e : extremum a n=minimumSupport a t := high.symm
    rw [e]
    exact ⟨t,sz,minimum_attained a t,minimum_le a t⟩

omit [DecidableEq α] in
theorem extremum_one_leaf (a:α) : extremum a 1=1 := by
  unfold extremum
  rw [table,Finset.sup_singleton]
  change minimumSupport a .tip=1
  have lo := singleton_coordinate a (Plan.tip (r:=Fintype.card α))
  omega

private theorem all_one_state {t u k} (p:Plan 1 t u k) : k=leaves t := by
  induction p with
  | tip => rfl
  | left h bad _ => have := h.bounds (by decide);omega
  | right h bad _ => have := h.bounds (by decide);omega
  | both h j hi hj => simp [leaves,hi,hj]

omit [DecidableEq α] in
theorem extremum_one_state (a:α) (ha:Fintype.card α=1) (n:ℕ) (hn:0<n) : extremum a n=n := by
  obtain ⟨p,hp,eq⟩ := sup_mem_of_nonempty (f:=fun p=>p (first a)) (table_nonempty (Fintype.card α) n hn)
  obtain ⟨t,st,rfl⟩ := (table_iff ..).mp hp
  change (table _ _).sup _=_
  rw [←eq]
  have hr := Fintype.card_pos_iff.mpr (show Nonempty α from ⟨a⟩)
  have pos := (singleton_coordinate a (singleton_plan _ hr t)).1
  have pl := (profile_rep _ hr t).1 _ _ ((mem_entries ..).mpr ⟨first a,pos,rfl,rfl⟩)
  have restrict {u k:ℕ} (p:Plan (Fintype.card α) t u k) : k=leaves t := all_one_state (ha ▸ p)
  exact (restrict pl).trans st

end FitchExtremum.Profiles
