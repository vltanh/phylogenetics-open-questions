import ConditionalColless

namespace ConditionalColless.Subsets
open Finset

/-- Number of rooted binary topologies on m distinct leaves, with zero at m=0. -/
def N : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | m+2 => (2*m+1:ℚ)*N (m+1)

@[simp] theorem N_zero : N 0=0 := rfl
@[simp] theorem N_one : N 1=1 := rfl

private theorem N_succ {m : ℕ} (h : 0<m) : N (m+1)=(2*(m:ℚ)-1)*N m := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  rw [N]; push_cast; ring

theorem N_pos {m : ℕ} (h : 0<m) : 0<N m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => omega
    | succ m => cases m with
      | zero => decide
      | succ m => rw [N]; exact mul_pos (by positivity) (ih _ (by omega) (by omega))

/-- All root splits for which the prescribed additional labels U accompany
the distinguished leaf. A vanishing factor handles the improper root split. -/
def splitTotal (M : Finset ℕ) : ℚ := ∑ U ∈ M.powerset,N (U.card+1)*N (M\U).card

private theorem split_insert {M : Finset ℕ} {x : ℕ} (hx : x∉M) :
    splitTotal (insert x M) = 2*(M.card:ℚ)*splitTotal M+N (M.card+1) := by
  classical
  have xa (U : Finset ℕ) (hu : U∈M.powerset) : x∉U := fun h=>hx (mem_powerset.mp hu h)
  have xf (U : Finset ℕ) : x∉M\U := fun h=>hx (mem_sdiff.mp h).1
  unfold splitTotal
  rw [powerset_insert,Finset.sum_union]
  · rw [sum_image]
    · rw [← sum_add_distrib, mul_sum]
      trans ∑ U ∈ M.powerset, (2*(M.card:ℚ)*(N (U.card+1)*N (M\U).card) +
        if U=M then N (M.card+1) else 0)
      · apply sum_congr rfl
        intro U hu
        have sub := mem_powerset.mp hu
        have diff₁ : insert x M \ U = insert x (M\U) := by ext y; by_cases e:y=x <;> simp_all
        have diff₂ : insert x M \ insert x U = M\U := by ext y; by_cases e:y=x <;> simp_all
        simp only [diff₁,diff₂,card_insert_of_not_mem (xa U hu),card_insert_of_not_mem (xf U)]
        by_cases e: U=M
        · subst U; simp
        · have strict : U ⊂ M := Finset.ssubset_iff_subset_ne.mpr ⟨sub,e⟩
          have hp : 0<(M\U).card := by have := card_sdiff_add_card_eq_card sub; have := card_lt_card strict; omega
          have sz := card_sdiff_add_card_eq_card sub
          have hq : ((M\U).card:ℚ)+U.card=M.card := by exact_mod_cast sz
          rw [if_neg e,N_succ hp,N_succ (by omega : 0<U.card+1)]
          push_cast
          rw [←hq]; ring
      · simp [sum_add_distrib]
    · intro A hA B hB eq
      simpa [xa A hA,xa B hB] using congrArg (fun u : Finset ℕ => u.erase x) eq
  · apply disjoint_left.mpr
    rintro A hA hB
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hB
    exact hx (mem_powerset.mp hA (mem_insert_self ..))

theorem split_total {M : Finset ℕ} (h : M.Nonempty) : splitTotal M=N (M.card+1) := by
  classical
  induction M using Finset.induction_on with
  | empty => simp at h
  | @insert x M hx ih =>
    rw [split_insert hx,card_insert_of_not_mem hx]
    by_cases m : M.Nonempty
    · rw [ih m,N]; ring
    · have e := not_nonempty_iff_eq_empty.mp m
      subst M
      simp [N]

def anchored (D : Finset ℕ) (a : ℕ) := D.powerset.filter fun A => a∈A ∧ A≠D

private theorem anchored_mem {D A : Finset ℕ} {a : ℕ} :
    A∈anchored D a ↔ A⊆D ∧ a∈A ∧ A≠D := by simp [anchored]

private theorem roots_anchored {D : Finset ℕ} (h : D.Nonempty) :
    rootSplits ∅ D = anchored D (D.min' h) := by
  ext A
  simp only [rootSplits,mem_filter,mem_powerset,anchored_mem]
  constructor
  · rintro ⟨sub,ha,hb,eq⟩
    have mn : ↑(A.min' ha) = D.min := (Finset.coe_min' ha).trans eq.1
    have eq' : A.min' ha = D.min' h := WithTop.coe_injective (mn.trans (Finset.coe_min' h).symm)
    exact ⟨sub,eq' ▸ A.min'_mem ha,fun e=>by subst A; simp at hb⟩
  · rintro ⟨sub,ha,ne⟩
    have na : A.Nonempty := ⟨_,ha⟩
    have nb : (D\A).Nonempty := sdiff_nonempty.mpr (fun bad=>ne (Subset.antisymm sub bad))
    have mn : A.min' na=D.min' h := le_antisymm (Finset.min'_le _ _ ha) (Finset.min'_le _ _ (sub (A.min'_mem na)))
    exact ⟨sub,na,nb,by rw [←coe_min' na,←coe_min' h,mn]; simp⟩


private theorem diff_diff {D A : Finset ℕ} (h : A⊆D) : D\(D\A)=A := by ext x; simp; aesop

private def orient (D : Finset ℕ) (b : ℕ) (A : Finset ℕ) := if b∈A then A else D\A

private theorem orient_mem {a b : ℕ} {D A : Finset ℕ} (ha : A∈anchored D a) (hb : b∈D) :
    orient D b A∈anchored D b := by
  obtain ⟨sub,ma,proper⟩ := anchored_mem.mp ha
  rw [anchored_mem]
  by_cases h : b∈A
  · exact ⟨by simpa [orient,h] using sub,by simp [orient,h],by simpa [orient,h] using proper⟩
  · simp only [orient,if_neg h]
    exact ⟨sdiff_subset,mem_sdiff.mpr ⟨hb,h⟩,fun e=>by
      have hh : a∈D\A := e.symm ▸ sub ma
      exact (mem_sdiff.mp hh).2 ma⟩

private theorem orient_back {a b : ℕ} {D A : Finset ℕ} (ha : A∈anchored D a) :
    orient D a (orient D b A)=A := by
  obtain ⟨sub,ma,_⟩ := anchored_mem.mp ha
  by_cases h : b∈A <;> simp [orient,h,ma,diff_diff sub]

private theorem swap_anchor {D : Finset ℕ} {a b : ℕ} (ma : a∈D) (mb : b∈D)
    (f : Finset ℕ → Finset ℕ → ℚ) (s : ∀ A B, f A B=f B A) :
    (∑ A ∈ anchored D a,f A (D\A)) = ∑ A∈anchored D b,f A (D\A) := by
  apply sum_bij' (fun A _=>orient D b A) (fun B _=>orient D a B)
  · exact fun _ h=>orient_mem h mb
  · exact fun _ h=>orient_mem h ma
  · exact fun _ h=>orient_back h
  · exact fun _ h=>orient_back h
  · intro A h
    by_cases yes:b∈A <;> simp [orient,yes,diff_diff (anchored_mem.mp h).1,s A (D\A)]

private theorem count_anchor {D : Finset ℕ} {a : ℕ} (ha : a∈D) (hd : 2≤D.card) :
    (∑ A∈anchored D a,N A.card*N (D\A).card) = N D.card := by
  let M := D.erase a
  have hm : M.card+1=D.card := by exact card_erase_add_one ha
  have hn : M.Nonempty := card_pos.mp (by omega)
  rw [← hm,← split_total hn]
  unfold splitTotal
  let L := M.powerset.erase M
  have memM : M∈M.powerset := mem_powerset.mpr (Subset.rfl)
  have split : ∑ U∈M.powerset,N (U.card+1)*N (M\U).card = ∑ U∈L,N (U.card+1)*N (M\U).card := by
    rw [← sum_erase_add _ _ memM]; simp [L]
  rw [split]
  refine sum_bij' (fun A _=>A.erase a) (fun U _=>insert a U) ?_ ?_ ?_ ?_ ?_
  · intro A h
    obtain ⟨sub,ma,prop⟩ := anchored_mem.mp h
    simp only [L,M,mem_erase,mem_powerset]
    exact ⟨fun eq=>prop (by simpa [ma,ha] using congrArg (insert a) eq),fun x hx=>mem_erase.mpr ⟨(mem_erase.mp hx).1,sub (mem_erase.mp hx).2⟩⟩
  · intro U h
    obtain ⟨ne,sub⟩ := mem_erase.mp h
    rw [anchored_mem]
    have s := mem_powerset.mp sub
    have na : a∉U := fun m=>not_mem_erase a D (s m)
    exact ⟨insert_subset ha (Subset.trans s (erase_subset ..)),mem_insert_self ..,fun eq=>ne (by simpa [M,na] using congrArg (fun u : Finset ℕ=>u.erase a) eq)⟩
  · intro A h; exact insert_erase (anchored_mem.mp h).2.1
  · intro U h
    have s := mem_powerset.mp (mem_erase.mp h).2
    have na : a∉U := fun m=>not_mem_erase a D (s m)
    simp [na]
  · intro A h
    have ma := (anchored_mem.mp h).2.1
    have diff : M\(A.erase a)=D\A := by ext x; by_cases e:x=a <;> simp_all [M]
    rw [diff,card_erase_add_one ma]


/-- The coefficient of a local root toll on a particular internal clade. -/
def outside (D C : Finset ℕ) : ℚ := if C⊆D ∧ 2≤C.card then N (D.card-C.card+1) else 0

private theorem contraction {D C : Finset ℕ} {a : ℕ} (ca : a∈C) (sub : C⊆D) (proper : C≠D) :
    (∑ A ∈ (anchored D a).filter (C⊆·), N (A.card-C.card+1)*N (D\A).card)=
      N (D.card-C.card+1) := by
  classical
  let E := insert a (D\C)
  have ae : a∈E := mem_insert_self ..
  have ac : a∉D\C := fun h=>(mem_sdiff.mp h).2 ca
  have ec : E.card=D.card-C.card+1 := by
    rw [show E.card=(D\C).card+1 from card_insert_of_not_mem ac]
    have := card_sdiff_add_card_eq_card sub; omega
  have lt : C.card<D.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,proper⟩)
  rw [←ec,←count_anchor ae (by omega)]
  have inverse (A : Finset ℕ) (s : C⊆A) : insert a (A\C) ∪ C=A := by
    ext x
    have hh : x∈C → x∈A := fun m=>s m
    by_cases h:x=a
    · subst x; simp [ca,s ca]
    · simp only [mem_union,mem_insert,mem_sdiff]; tauto
  have einv : E∪C=D := inverse D sub
  have inverse' (U : Finset ℕ) (s : U⊆E) (au : a∈U) : insert a ((U∪C)\C)=U := by
    ext x; by_cases h:x=a
    · simp [h,au]
    · simp only [mem_insert,mem_sdiff,mem_union]
      have imp (m:x∈U) : x∉C := by
        rcases mem_insert.mp (s m) with eq|yes
        · contradiction
        · exact (mem_sdiff.mp yes).2
      aesop
  refine sum_bij' (fun A _=>insert a (A\C)) (fun U _=>U∪C) ?_ ?_ ?_ ?_ ?_
  · intro A h
    obtain ⟨hA,s⟩ := mem_filter.mp h
    obtain ⟨ad,_,ne⟩ := anchored_mem.mp hA
    rw [anchored_mem]
    refine ⟨?_,mem_insert_self ..,fun eq=>ne ((inverse A s).symm.trans ((congrArg (· ∪ C) eq).trans einv))⟩
    exact insert_subset_insert _ (sdiff_subset_sdiff ad Subset.rfl)
  · intro U h
    obtain ⟨ue,au,ne⟩ := anchored_mem.mp h
    apply mem_filter.mpr
    rw [anchored_mem]
    have ed : E⊆D := insert_subset (sub ca) sdiff_subset
    refine ⟨⟨union_subset (Subset.trans ue ed) sub,mem_union_left _ au,?_⟩,subset_union_right⟩
    intro eq
    apply ne
    change U∪C=D at eq
    rw [←inverse' U ue au,eq]
  · intro A h; exact inverse A (mem_filter.mp h).2
  · intro U h; exact inverse' U (anchored_mem.mp h).1 (anchored_mem.mp h).2.1
  · intro A h
    obtain ⟨hA,ca'⟩ := mem_filter.mp h
    have ad := (anchored_mem.mp hA).1
    have notin : a∉A\C := fun m=>(mem_sdiff.mp m).2 ca
    have eq : E\(insert a (A\C))=D\A := by
      ext x
      by_cases e:x=a
      · subst x; simp [sub ca,ca' ca]
      · have i : x∈C → x∈A := fun m=>ca' m
        simp only [E,mem_sdiff,mem_insert]; tauto
    rw [eq,card_insert_of_not_mem notin]
    have sz := card_sdiff_add_card_eq_card ca'
    congr 3; omega

private theorem transfer {D C : Finset ℕ} (hd : 2≤D.card) (hc : C⊆D) :
    (∑ A∈rootSplits ∅ D, (outside A C*N (D\A).card + outside (D\A) C*N A.card)) =
      (if C=D then 0 else outside D C) := by
  classical
  by_cases big : 2≤C.card
  · have cd : C.Nonempty := card_pos.mp (by omega)
    let a := C.min' cd
    have ma : a∈C := C.min'_mem cd
    have dd : D.Nonempty := card_pos.mp (by omega)
    rw [roots_anchored dd,swap_anchor (D.min'_mem dd) (hc ma)
      (fun A B=>outside A C*N B.card+outside B C*N A.card) (fun _ _=>add_comm ..)]
    trans ∑ A∈(anchored D a).filter (C⊆·), N (A.card-C.card+1)*N (D\A).card
    · rw [sum_filter]
      apply sum_congr rfl
      intro A h
      have nsub : ¬C⊆D\A := fun s=>(mem_sdiff.mp (s ma)).2 (anchored_mem.mp h).2.1
      by_cases sub:C⊆A <;> simp [outside,big,sub,nsub]
    · by_cases same:C=D
      · subst C
        rw [if_pos rfl]
        apply sum_eq_zero
        intro A h
        obtain ⟨mem,s⟩ := mem_filter.mp h
        obtain ⟨as,_,ne⟩ := anchored_mem.mp mem
        exact False.elim (ne (Subset.antisymm as s))
      · rw [if_neg same,contraction ma hc same]
        simp [outside,hc,big]
  · simp [outside,big]


private theorem split_sizes {D A : Finset ℕ} (h : A∈rootSplits ∅ D) :
    A⊆D ∧ 0<A.card ∧ A.card<D.card ∧ 0<(D\A).card ∧ (D\A).card<D.card := by
  obtain ⟨m,ha,hb,_⟩ := mem_filter.mp h
  have sub := mem_powerset.mp m
  have pa := card_pos.mpr ha
  have pb := card_pos.mpr hb
  have sz := card_sdiff_add_card_eq_card sub
  exact ⟨sub,pa,by omega,pb,by omega⟩

private theorem fuel_same (w : ℕ → ℕ) (k l : ℕ) (D : Finset ℕ)
    (h : D.card≤k) (j : D.card≤l) : build ∅ w k D=build ∅ w l D := by
  induction k generalizing l D with
  | zero => cases l with
    | zero => rfl
    | succ l => simp [build,show D.card≤1 by omega]
  | succ k ih =>
    cases l with
    | zero => simp [build,show D.card≤1 by omega]
    | succ l =>
      by_cases small:D.card≤1
      · simp [build,small]
      · simp only [build,if_neg small]
        congr 1 <;> funext A
        · have sz := split_sizes A.property; exact ih _ _ (by omega) (by omega)
        · have sz := split_sizes A.property; exact ih _ _ (by omega) (by omega)

/-- The unrestricted weighted model on the child blocks of one polytomy. -/
def state (w : ℕ → ℕ) (D : Finset ℕ) := build ∅ w D.card D

private theorem state_tip {D : Finset ℕ} (h : D.card≤1) (w : ℕ → ℕ) :
    state w D=.tip (representative D) := by
  rw [state,fuel_same w _ 1 D le_rfl h]; simp [build,h]

private theorem state_node {D : Finset ℕ} (h : 2≤D.card) (w : ℕ → ℕ) :
    state w D=.node (rootSplits ∅ D) (fun A=>|weight w A-weight w (D\A)|)
      (fun A=>state w A) (fun A=>state w (D\A)) := by
  unfold state
  rw [fuel_same w D.card (D.card+1) D le_rfl (by omega)]
  simp only [build,if_neg (by omega : ¬D.card≤1)]
  congr 1 <;> funext A
  · have sz := split_sizes A.property; exact fuel_same w _ _ _ (by omega) le_rfl
  · have sz := split_sizes A.property; exact fuel_same w _ _ _ (by omega) le_rfl

theorem mass_state (w : ℕ → ℕ) (D : Finset ℕ) (hD : 0<D.card) : mass (state w D)=N D.card := by
  induction e:D.card using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases one:D.card=1
    · rw [state_tip (by omega)]; simp [mass,Outcome,←e,one]
    · have hd : 2≤D.card := by omega
      rw [state_node hd,mass_node,←e,←count_anchor (D.min'_mem (card_pos.mp hD)) hd,←roots_anchored]
      rw [←Finset.sum_attach _ (fun A=>N A.card*N (D\A).card)]
      apply sum_congr rfl
      intro A _
      have s := split_sizes A.property
      exact congrArg₂ (· * ·) (ih _ (by omega) _ s.2.1 rfl) (ih _ (by omega) _ s.2.2.2.1 rfl)

def grouped (U D : Finset ℕ) (f : Finset ℕ → ℚ) :=
  ∑ C∈U.powerset,outside D C*f C

private theorem grouped_tip {D U : Finset ℕ} (h : D.card≤1) (f : Finset ℕ→ℚ) : grouped U D f=0 := by
  apply sum_eq_zero
  intro C _
  have no : ¬(C⊆D ∧ 2≤C.card) := fun ⟨s,hc⟩=>by have := card_le_card s; omega
  simp [outside,no]

private theorem grouped_step {D U : Finset ℕ} (hd : 2≤D.card) (du : D⊆U) (f : Finset ℕ→ℚ) :
    grouped U D f =
      (∑ A∈rootSplits ∅ D, (N (D\A).card*grouped U A f+N A.card*grouped U (D\A) f))+f D := by
  have tr (C : Finset ℕ) :
      (∑ A∈rootSplits ∅ D, (outside A C*N (D\A).card + outside (D\A) C*N A.card)) =
      (if C=D then 0 else outside D C) := by
    by_cases s:C⊆D
    · exact transfer hd s
    · have ne : C≠D := fun e=>s (by rw [e])
      rw [if_neg ne,outside,if_neg (fun h=>s h.1)]
      apply sum_eq_zero
      intro A h
      have a := (split_sizes h).1
      have na : ¬C⊆A := fun hh=>s (Subset.trans hh a)
      have nb : ¬C⊆D\A := fun hh=>s (Subset.trans hh sdiff_subset)
      simp [outside,na,nb]
  have expand (A : Finset ℕ) : N (D\A).card*grouped U A f+N A.card*grouped U (D\A) f =
      ∑ C∈U.powerset, (outside A C*N (D\A).card + outside (D\A) C*N A.card)*f C := by
    unfold grouped
    rw [mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl (fun _ _=>by ring)
  rw [Finset.sum_congr rfl (fun A (_ : A∈rootSplits ∅ D)=>expand A)]
  rw [Finset.sum_comm (s:=rootSplits ∅ D) (t:=U.powerset)]
  unfold grouped
  trans (∑ C∈U.powerset, (if C=D then 0 else outside D C)*f C)+f D
  · have md : D∈U.powerset := mem_powerset.mpr du
    rw [←sum_erase_add _ _ md]
    conv_rhs => lhs; rw [←sum_erase_add _ _ md]
    simp only [if_true,zero_mul,add_zero]
    have self : outside D D=1 := by simp [outside,hd]
    rw [self,one_mul]
    congr 1
    exact sum_congr rfl (fun C h=>by rw [if_neg (mem_erase.mp h).1])
  · congr 1
    apply sum_congr rfl
    intro C _
    rw [←tr C,sum_mul]


/-- Weighted split toll, root conditional expectation, and two local contributions. -/
def toll (w : ℕ → ℕ) (D A : Finset ℕ) := |weight w A-weight w (D\A)|
def rootMean (w : ℕ → ℕ) (D A : Finset ℕ) :=
  mean (state w A) + mean (state w (D\A)) + toll w D A

def localNoise (w : ℕ → ℕ) (D : Finset ℕ) : ℚ :=
  ∑ A : rootSplits ∅ D, N A.val.card*N (D\A).card*(rootMean w D A-mean (state w D))^2

def localToll (w : ℕ → ℕ) (D : Finset ℕ) : ℚ :=
  ∑ A : rootSplits ∅ D, N A.val.card*N (D\A).card*toll w D A

private theorem grouped_noise {D U : Finset ℕ} (du : D⊆U) (hd : 0<D.card) (w : ℕ→ℕ) :
    correctionSum (state w D)=grouped U D (localNoise w) := by
  induction e:D.card using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases small : D.card≤1
    · rw [state_tip small,correctionSum,grouped_tip small]
    · have big : 2≤D.card := by omega
      rw [grouped_step big du,←sum_attach (rootSplits ∅ D)
        (fun A=> N (D\A).card*grouped U A (localNoise w)+N A.card*grouped U (D\A) (localNoise w))]
      unfold localNoise
      rw [show (rootSplits ∅ D).attach=univ by rfl,←sum_add_distrib]
      conv_lhs => rw [state_node big,correctionSum]
      rw [←state_node big w]
      apply sum_congr rfl
      intro A _
      have b := split_sizes A.property
      have hl := ih _ (by omega) (Subset.trans b.1 du) b.2.1 rfl
      have hr := ih _ (by omega) (Subset.trans sdiff_subset du) b.2.2.2.1 rfl
      simp only [mass_state w _ b.2.1,mass_state w _ b.2.2.2.1,hl,hr,jump,rootMean,toll,localNoise]
      rfl

private theorem grouped_mean {D U : Finset ℕ} (du : D⊆U) (hd : 0<D.card) (w : ℕ→ℕ) :
    N D.card * mean (state w D)=grouped U D (localToll w) := by
  induction e:D.card using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases small : D.card≤1
    · rw [state_tip small,grouped_tip small]
      simp [mean,score,Outcome]
    · have big : 2≤D.card := by omega
      rw [grouped_step big du,←sum_attach (rootSplits ∅ D)
        (fun A=> N (D\A).card*grouped U A (localToll w)+N A.card*grouped U (D\A) (localToll w))]
      change N n * mean (state w D) = _ + ∑ A : rootSplits ∅ D,_
      rw [show (rootSplits ∅ D).attach=univ by rfl,←sum_add_distrib]
      conv_lhs => rw [state_node big,mean_node]
      rw [←state_node big w,mass_state w D hd,←e]
      have pos := N_pos hd
      rw [mul_div_cancel₀ _ (ne_of_gt pos)]
      apply sum_congr rfl
      intro A _
      have b := split_sizes A.property
      have hl := ih _ (by omega) (Subset.trans b.1 du) b.2.1 rfl
      have hr := ih _ (by omega) (Subset.trans sdiff_subset du) b.2.2.2.1 rfl
      rw [mass_state w _ b.2.1,mass_state w _ b.2.2.2.1,←hl,←hr]
      unfold toll
      ring

/-- Explicit subset mean for weighted labelled PDA on the child set. -/
theorem subset_mean (D : Finset ℕ) (w : ℕ→ℕ) (hd : 0<D.card) :
    mean (state w D) = grouped D D (localToll w)/N D.card := by
  rw [←grouped_mean Subset.rfl hd w]
  field_simp [ne_of_gt (N_pos hd)]

theorem state_variance (D : Finset ℕ) (w : ℕ→ℕ) (hd : 0<D.card) :
    variance (state w D) = grouped D D (localNoise w)/N D.card := by
  rw [variance_split_sum,grouped_noise Subset.rfl hd,mass_state w D hd]

/-- Double-factorial clade weights, applied to the variance of the actual
uniform distribution on all unordered labelled trees on the child set. -/
theorem subset_variance (D : Finset ℕ) (w : ℕ→ℕ) (hd : 0<D.card) :
    let g := state w D
    letI := Fintype.ofEquiv (Outcome g) (refinementEquiv ∅ D w hd)
    let m := (∑ t : Refinements ∅ D, colless w t.val)/(Fintype.card (Refinements ∅ D) : ℚ)
    (∑ t : Refinements ∅ D,(colless w t.val-m)^2)/(Fintype.card (Refinements ∅ D) : ℚ) =
      grouped D D (localNoise w)/N D.card := by
  have ev := conditional_variance ∅ D w hd
  exact ev.trans (congrArg₂ (· / ·) (grouped_noise Subset.rfl hd w) (mass_state w D hd))


/-- Explicit mean and split noise computed from child sizes alone. -/
def subsetMean (w : ℕ→ℕ) (D : Finset ℕ) := grouped D D (localToll w)/N D.card

def subsetNoise (w : ℕ→ℕ) (D : Finset ℕ) :=
  ∑ A : rootSplits ∅ D, N A.val.card*N (D\A).card *
    (subsetMean w A+subsetMean w (D\A)+toll w D A-subsetMean w D)^2

theorem noise_eq (w : ℕ→ℕ) (D : Finset ℕ) : localNoise w D=subsetNoise w D := by
  apply sum_congr rfl
  intro A _
  have s := split_sizes A.property
  have hd : 0<D.card := by omega
  simp only [rootMean,subsetMean,subset_mean _ _ s.2.1,subset_mean _ _ s.2.2.2.1,subset_mean _ _ hd]

theorem grouped_explicit (w : ℕ→ℕ) (D : Finset ℕ) :
    grouped D D (localNoise w)=grouped D D (subsetNoise w) := by
  rw [funext (noise_eq w)]

end ConditionalColless.Subsets
