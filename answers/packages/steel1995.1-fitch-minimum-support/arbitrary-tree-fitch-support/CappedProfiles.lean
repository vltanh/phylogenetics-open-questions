module
public import ProfileEnumeration

@[expose] public section
namespace FitchExtremum.Profiles
open Finset

def capCosts {r:ℕ} (p:Profile r) (i:Fin r) :=
  (univ.filter (fun j : Fin r => (j ≤ i) ∧ 0 < p j)).image p

def envelope {r:ℕ} (p:Profile r) (i:Fin r) :=
  if h:(capCosts p i).Nonempty then (capCosts p i).min' h else 0

def cap (r:ℕ) (t:Shape) : Profile r := envelope (profile r t)

private theorem hp0 (r:ℕ) (t:Shape) (i:Fin r) : (capCosts (profile r t) i).Nonempty := by
  have hr := Nat.zero_lt_of_lt i.isLt
  obtain ⟨k,_,m⟩ := (profile_rep r hr t).2 _ _ (singleton_plan r hr t)
  obtain ⟨j,positive,eq,hk⟩ := (mem_entries ..).mp m
  exact ⟨_,mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by change j.val ≤ i.val;omega,positive⟩,rfl⟩⟩

theorem cap_attained (r:ℕ) (t:Shape) (i:Fin r) : ∃ u : ℕ, (u ≤ i.val+1) ∧ Plan r t u (cap r t i) := by
  have h:=hp0 r t i
  have eq : cap r t i=(capCosts (profile r t) i).min' h := by simp [cap,envelope,h]
  obtain ⟨j,hj,val⟩ := mem_image.mp (min'_mem _ h)
  obtain ⟨_,le,pos⟩ := mem_filter.mp hj
  refine ⟨j.val+1,Nat.add_le_add_right le 1,?_⟩
  rw [eq,←val]
  exact (profile_rep _ (Nat.zero_lt_of_lt i.isLt) t).1 _ _ ((mem_entries ..).mpr ⟨j,pos,rfl,rfl⟩)

theorem cap_le_plan (r:ℕ) (t:Shape) (i:Fin r) {u k:ℕ} (p:Plan r t u k) (hu:u ≤ i.val+1) :
    cap r t i ≤ k := by
  have h:=hp0 r t i
  obtain ⟨c,ck,m⟩ := (profile_rep r (Nat.zero_lt_of_lt i.isLt) t).2 _ _ p
  obtain ⟨j,hj,rfl,rfl⟩ := (mem_entries ..).mp m
  have mm : profile r t j∈capCosts (profile r t) i :=
    mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by change j.val ≤ i.val;omega,hj⟩,rfl⟩
  simpa [cap,envelope,h] using (min'_le _ _ mm).trans ck

theorem cap_pos (r:ℕ) (t:Shape) (i:Fin r) : 0<cap r t i := by
  obtain ⟨u,_,p⟩:=cap_attained r t i
  exact (p.bounds (Nat.zero_lt_of_lt i.isLt)).2.2.1

theorem cap_antitone (r:ℕ) (t:Shape) : Antitone (cap r t) := by
  intro i j le
  obtain ⟨u,ui,p⟩ := cap_attained r t i
  exact cap_le_plan _ _ _ p (ui.trans (Nat.add_le_add_right le 1))

theorem cap_le_leaves (r:ℕ) (t:Shape) (i:Fin r) : cap r t i ≤ leaves t :=
  cap_le_plan _ _ _ (singleton_plan _ (Nat.zero_lt_of_lt i.isLt) _) (by omega)

theorem cap_tip (r:ℕ) (i:Fin r) : cap r .tip i=1 := by
  have lo:=cap_pos r .tip i
  have hi:=cap_le_leaves r .tip i
  change cap r .tip i ≤ 1 at hi;omega

theorem cap_first {α:Type*} [Fintype α] (a:α) (t:Shape) :
    cap (Fintype.card α) t (first a)=minimumSupport a t := by
  have hr:=Fintype.card_pos_iff.mpr (show Nonempty α from ⟨a⟩)
  have pos := (singleton_coordinate a (singleton_plan _ hr t)).1
  have single : Plan (Fintype.card α) t 1 (minimumSupport a t) :=
    (profile_rep _ hr t).1 _ _ ((mem_entries ..).mpr ⟨first a,pos,rfl,rfl⟩)
  apply le_antisymm (cap_le_plan _ _ _ single le_rfl)
  obtain ⟨u,le,p⟩:=cap_attained _ t (first a)
  change u ≤ 1 at le
  have := p.bounds hr
  obtain rfl : u=1 := by omega
  exact (singleton_coordinate a p).2

theorem cap_unary_left (r:ℕ) (l s:Shape) (i j:Fin r) (e:j.val+1=i.val) :
    cap r (.fork l s) i ≤ cap r l j := by
  obtain ⟨u,uj,p⟩:=cap_attained r l j
  exact cap_le_plan _ _ _ (.left p (by omega)) (by omega)

theorem cap_unary_right (r:ℕ) (l s:Shape) (i j:Fin r) (e:j.val+1=i.val) :
    cap r (.fork l s) i ≤ cap r s j := by
  obtain ⟨u,uj,p⟩:=cap_attained r s j
  exact cap_le_plan _ _ _ (.right p (by omega)) (by omega)

theorem cap_both (r:ℕ) (l s:Shape) (i j k:Fin r)
    (fits : (j.val+1)+(k.val+1) ≤ r+(i.val+1)) :
    cap r (.fork l s) i ≤ cap r l j+cap r s k := by
  obtain ⟨u,uj,p⟩:=cap_attained r l j
  obtain ⟨v,vk,q⟩:=cap_attained r s k
  exact cap_le_plan _ _ _ (.both p q) (by omega)

def capChoices {r:ℕ} (p q:Profile r) (i:Fin r) : Finset ℕ :=
  ((univ.filter (fun j:Fin r=>j.val+1=i.val)).image p ∪ (univ.filter (fun j:Fin r=>j.val+1=i.val)).image q) ∪
    (univ.filter (fun z:Fin r×Fin r=>(z.1.val+1)+(z.2.val+1) ≤ r+(i.val+1))).image (fun z=>p z.1+q z.2)

theorem choice_nonempty {r:ℕ} (p q:Profile r) (i:Fin r) : (capChoices p q i).Nonempty := by
  let z : Fin r:=⟨0,Nat.zero_lt_of_lt i.isLt⟩
  exact ⟨_,mem_union_right _ (mem_image.mpr ⟨(z,z),mem_filter.mpr ⟨mem_univ _,by dsimp[z];omega⟩,rfl⟩)⟩

def capCombine {r:ℕ} (p q:Profile r) (i:Fin r) := (capChoices p q i).min' (choice_nonempty p q i)

theorem cap_fork (r:ℕ) (l s:Shape) : cap r (.fork l s)=capCombine (cap r l) (cap r s) := by
  funext i
  have hr:= Nat.zero_lt_of_lt i.isLt
  apply le_antisymm
  · apply le_min'
    intro v hv
    rcases mem_union.mp hv with v|v
    · rcases mem_union.mp v with v|v
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp v; exact cap_unary_left _ _ _ _ _ (mem_filter.mp hj).2
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp v; exact cap_unary_right _ _ _ _ _ (mem_filter.mp hj).2
    · obtain ⟨⟨j,k⟩,hk,rfl⟩ := mem_image.mp v; exact cap_both _ _ _ _ _ _ (mem_filter.mp hk).2
  · obtain ⟨u,le,p⟩:=cap_attained r (.fork l s) i
    generalize ce : cap r (.fork l s) i = c at p ⊢
    cases p with
    | @left _ _ v k pl lim =>
      have := pl.bounds hr
      let j : Fin r:=⟨i.val-1,by omega⟩
      have jv : j.val+1=i.val := by dsimp[j];omega
      apply (min'_le _ (cap r l j) (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,jv⟩,rfl⟩)))).trans
      exact cap_le_plan _ _ _ pl (by omega)
    | @right _ _ v k pl lim =>
      have := pl.bounds hr
      let j : Fin r:=⟨i.val-1,by omega⟩
      have jv : j.val+1=i.val := by dsimp[j];omega
      apply (min'_le _ (cap r s j) (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,jv⟩,rfl⟩)))).trans
      exact cap_le_plan _ _ _ pl (by omega)
    | @both _ _ u v k j pl pr =>
      have ua := pl.bounds hr
      have va := pr.bounds hr
      let x : Fin r:=⟨u-1,by omega⟩
      let y : Fin r:=⟨v-1,by omega⟩
      have ex : x.val+1=u := by dsimp[x];omega
      have ey : y.val+1=v := by dsimp[y];omega
      have mem:(cap r l x+cap r s y)∈capChoices (cap r l) (cap r s) i :=
        mem_union_right _ (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,by change x.val+1+(y.val+1) ≤ _;omega⟩,rfl⟩)
      exact (min'_le _ _ mem).trans (Nat.add_le_add (cap_le_plan _ _ _ pl ex.ge) (cap_le_plan _ _ _ pr ey.ge))


/-- Deduplicated profiles for all nonempty rooted binary tree orders. -/
def capTable (r:ℕ) : (n:ℕ)→Finset (Profile r)
  | 0 => ∅
  | 1 => {cap r .tip}
  | n+2 => (antidiagonal n).attach.biUnion (fun z=>
    ((capTable r (z.val.1+1)).product (capTable r (z.val.2+1))).image (fun pq=>capCombine pq.1 pq.2))
termination_by n=>n
decreasing_by all_goals have s:=Finset.mem_antidiagonal.mp z.property; omega

theorem cap_table_iff (r n:ℕ) (p:Profile r) :
    p∈capTable r n ↔ ∃t:Shape,leaves t=n ∧ cap r t=p := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    cases n with
    | zero =>
      rw [capTable]; simp only [notMem_empty,false_iff,not_exists]
      intro t ⟨sz,_⟩; have := leaves_pos t; omega
    | succ n =>
      cases n with
      | zero =>
        rw [capTable,mem_singleton]
        constructor
        · rintro rfl; exact ⟨.tip,rfl,rfl⟩
        · rintro ⟨t,sz,rfl⟩; cases t with
          | tip => rfl
          | fork l s => have := leaves_pos l; have := leaves_pos s; simp only [leaves] at sz; omega
      | succ n =>
        rw [capTable]
        constructor
        · intro mem
          obtain ⟨z,_,hz⟩ := mem_biUnion.mp mem
          obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hz
          have eq:=Finset.mem_antidiagonal.mp z.property
          obtain ⟨hp,hq⟩ := mem_product.mp hpq
          obtain ⟨l,ls,rfl⟩ := (ih _ (by omega) _).mp hp
          obtain ⟨t,ts,rfl⟩ := (ih _ (by omega) _).mp hq
          exact ⟨.fork l t,by simp only [leaves,ls,ts]; omega,cap_fork ..⟩
        · rintro ⟨t,sz,rfl⟩
          cases t with
          | tip => simp [leaves] at sz
          | fork l s =>
            have pl := leaves_pos l
            have ps := leaves_pos s
            simp only [leaves] at sz
            let z : ↥(antidiagonal n) := ⟨(leaves l-1,leaves s-1),Finset.mem_antidiagonal.mpr (by dsimp;omega)⟩
            apply mem_biUnion.mpr
            refine ⟨z,mem_attach _ _,mem_image.mpr ⟨(cap r l,cap r s),mem_product.mpr ⟨?_,?_⟩,(cap_fork ..).symm⟩⟩
            · exact (ih _ (by dsimp [z];omega) _).mpr ⟨l,by dsimp[z];omega,rfl⟩
            · exact (ih _ (by dsimp [z];omega) _).mpr ⟨s,by dsimp[z];omega,rfl⟩


theorem cap_table_image (r n:ℕ) : capTable r n=(table r n).image envelope := by
  ext p
  constructor
  · rintro hp
    obtain ⟨t,ht,rfl⟩ := (cap_table_iff ..).mp hp
    exact mem_image.mpr ⟨profile r t,(table_iff ..).mpr ⟨t,ht,rfl⟩,rfl⟩
  · rintro hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    obtain ⟨t,ht,rfl⟩ := (table_iff ..).mp hv
    exact (cap_table_iff ..).mpr ⟨t,ht,rfl⟩

theorem cap_extremum {α:Type*} [Fintype α] (a:α) (n:ℕ) :
    (capTable (Fintype.card α) n).sup (fun p=>p (first a))=extremum a n := by
  rw [cap_table_image,Finset.sup_image]
  unfold extremum
  apply Finset.sup_congr rfl
  intro p hp
  obtain ⟨t,_,rfl⟩ := (table_iff ..).mp hp
  exact cap_first a t


/-- The capped coordinates are exact literal Fitch support minima under
a constraint on the cardinality of the root message containing the target. -/
theorem cap_coloring {α:Type*} [DecidableEq α] [Fintype α] (a:α) (t:Shape)
    (i:Fin (Fintype.card α)) : ∃c:Coloring α t,
    a∈message c ∧ (message c).card ≤ i.val+1 ∧ count a c=cap (Fintype.card α) t i := by
  obtain ⟨u,hu,pl⟩:=cap_attained (Fintype.card α) t i
  have hr:=Fintype.card_pos_iff.mpr (show Nonempty α from ⟨a⟩)
  obtain ⟨up,ur,_,_⟩ := pl.bounds hr
  let E:Finset α:=univ.erase a
  have nE : E.card=Fintype.card α-1 := by simp [E]
  obtain ⟨P,inc,sz⟩ := exists_subset_card_eq (s:=E) (n:=u-1) (by omega)
  have outside : a∉P := fun hm=>(mem_erase.mp (inc hm)).1 rfl
  have size : (insert a P).card=u := by rw [card_insert_of_notMem outside,sz];omega
  obtain ⟨c,mc,cost⟩:=realize a pl (insert a P) (mem_insert_self ..) size
  exact ⟨c,mc ▸ mem_insert_self ..,mc ▸ size ▸ hu,cost⟩

theorem cap_le_coloring {α:Type*} [DecidableEq α] [Fintype α] (a:α) {t:Shape}
    (i:Fin (Fintype.card α)) (c:Coloring α t) (hit:a∈message c) (size:(message c).card ≤ i.val+1) :
    cap (Fintype.card α) t i ≤ count a c := by
  obtain ⟨u,k,pl,low,cheap⟩:=extract c hit
  exact (cap_le_plan _ t i pl (low.trans size)).trans cheap

/-- For each left budget retain just the largest admissible right budget.
Monotonicity then reduces evaluation of a whole profile to O(r²) choices. -/
def rightBudget {r:ℕ} (i j:Fin r) : Fin r :=
  ⟨min (r-1) (r+i.val-(j.val+1)),by have := i.isLt;omega⟩

def fastChoices {r:ℕ} (p q:Profile r) (i:Fin r) :=
  ((univ.filter (fun j:Fin r=>j.val+1=i.val)).image p ∪ (univ.filter (fun j:Fin r=>j.val+1=i.val)).image q) ∪
    univ.image (fun j=>p j+q (rightBudget i j))

theorem fast_choice_mem {r:ℕ} (p q:Profile r) (i j:Fin r) :
    p j+q (rightBudget i j)∈fastChoices p q i := mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)

def fastCombine {r:ℕ} (p q:Profile r) (i:Fin r) :=
  (fastChoices p q i).min' ⟨_,fast_choice_mem p q i i⟩

theorem fast_eq {r:ℕ} (p q:Profile r) (hq:Antitone q) : fastCombine p q=capCombine p q := by
  funext i
  have fit (j:Fin r) : j.val+1+((rightBudget i j).val+1) ≤ r+(i.val+1) := by
    dsimp [rightBudget];have := j.isLt;omega
  have upper (j k:Fin r) (hl:j.val+1+(k.val+1) ≤ r+(i.val+1)) : k ≤ rightBudget i j := by
    change k.val ≤ min _ _;have := k.isLt;omega
  apply le_antisymm
  · apply le_min'
    intro a ha
    rcases mem_union.mp ha with un|both
    · exact min'_le _ _ (mem_union_left _ un)
    · obtain ⟨⟨j,k⟩,hk,rfl⟩ := mem_image.mp both
      have dom := hq (upper j k (mem_filter.mp hk).2)
      exact (min'_le _ _ (fast_choice_mem p q i j)).trans (Nat.add_le_add_left dom _)
  · apply le_min'
    intro a ha
    rcases mem_union.mp ha with un|both
    · exact min'_le _ _ (mem_union_left _ un)
    · obtain ⟨j,_,rfl⟩ := mem_image.mp both
      exact min'_le _ _ (mem_union_right _ (mem_image.mpr ⟨(j,rightBudget i j),mem_filter.mpr ⟨mem_univ _,fit j⟩,rfl⟩))

end FitchExtremum.Profiles
