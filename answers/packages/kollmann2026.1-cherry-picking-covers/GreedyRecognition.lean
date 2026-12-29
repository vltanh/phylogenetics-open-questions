import Phylogeny

namespace CherryPickingCovers
open Finset

/-- Nonsingleton hierarchy traces treat the two taxa equally. Each nonsingleton
requested trace containing the first taxon must also contain the second. -/
def Dominates (H P : Hierarchy) (D : Taxa) (x y : ℕ) :=
  (∀ A∈H,2≤(A∩D).card → (x∈A ↔ y∈A)) ∧
  (∀ A∈P,2≤(A∩D).card → x∈A → y∈A)

def Eligible (H P : Hierarchy) (D : Taxa) (x y : ℕ) := x∈D ∧ y∈D ∧ x≠y ∧ Dominates H P D x y

instance (H P : Hierarchy) (D : Taxa) (x y : ℕ) : Decidable (Eligible H P D x y) := by
  unfold Eligible Dominates;infer_instance

theorem eligible_iff (H P D x y) : Eligible H P D x y ↔ Cherry H D x y ∧ safe P D x y := by
  constructor
  · rintro ⟨a,b,n,eq,inc⟩
    refine ⟨⟨a,b,n,fun C cm sep=>?_⟩,fun C cm xc big=>inc _ cm big xc⟩
    by_contra! more;exact sep (eq _ cm more)
  · rintro ⟨⟨a,b,n,h⟩,s⟩
    refine ⟨a,b,n,fun C cm big=>?_,fun C cm big xc=>s _ cm xc big⟩
    by_contra bad;have small:=h _ cm bad;omega

theorem Dominates.trans {H P D x y z} (a:Dominates H P D x y) (b:Dominates H P D y z) :
    Dominates H P D x z := ⟨fun _ cm big=>(a.1 _ cm big).trans (b.1 _ cm big),
      fun _ cm big xc=>b.2 _ cm big (a.2 _ cm big xc)⟩

theorem Dominates.restrict {H P D E x y} (d:Dominates H P D x y) (sub:E⊆D) : Dominates H P E x y :=
  ⟨fun _ m sz=>d.1 _ m (sz.trans (card_le_card (inter_subset_inter_left sub))),
   fun _ m sz=>d.2 _ m (sz.trans (card_le_card (inter_subset_inter_left sub)))⟩

inductive Can (H P : Hierarchy) : Taxa → Prop
  | stop {D} (one:D.card=1) : Can H P D
  | step {D x y} (eligible:Eligible H P D x y) (tail:Can H P (D.erase x)) : Can H P D

theorem can_joint {H P D} (ne:Finset.Nonempty D) : Can H P D ↔ Joint H D P := by
  induction n:D.card using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases one:D.card=1
    · have j:Joint H D P := by
        refine ⟨[],.stop one,fun A _=>?_⟩
        have s:=card_le_card (show A∩D⊆D from inter_subset_right)
        simpa [Tight,within,one] using s
      exact iff_of_true (.stop one) j
    have p:=card_pos.mpr ne
    rw [joint_step (by omega : 2≤D.card)]
    have tail (x y) (a:Eligible H P D x y) : Can H P (D.erase x) ↔ Joint H (D.erase x) P := by
      have sz:=card_erase_of_mem a.1
      exact ih (D.erase x).card (by omega) ⟨y,mem_erase.mpr ⟨a.2.2.1.symm,a.2.1⟩⟩ rfl
    constructor
    · intro c;cases c with
      | stop q => contradiction
      | @step _ x y a rem =>
        obtain ⟨ch,s⟩:=(eligible_iff ..).mp a
        exact ⟨x,a.1,y,a.2.1,ch,s,(tail _ _ a).mp rem⟩
    · rintro ⟨x,_,y,_,ch,s,j⟩
      have a:=(eligible_iff ..).mpr ⟨ch,s⟩
      exact .step a ((tail _ _ a).mpr j)

private theorem map_inter (f : ℕ≃ℕ) {A D X : Taxa} (sub:X⊆D) (pres:∀ z∈D,z∈A ↔ f z∈A) :
    (A∩X).map f.toEmbedding=A∩X.map f.toEmbedding := by
  ext i;constructor
  · intro h;obtain ⟨j,jm,rfl⟩:=mem_map.mp h
    obtain ⟨ja,jx⟩:=mem_inter.mp jm
    exact mem_inter.mpr ⟨(pres _ (sub jx)).mp ja,mem_map.mpr ⟨j,jx,rfl⟩⟩
  · intro h;obtain ⟨ia,im⟩:=mem_inter.mp h;obtain ⟨j,jm,rfl⟩:=mem_map.mp im
    exact mem_map.mpr ⟨j,mem_inter.mpr ⟨(pres _ (sub jm)).mpr ia,jm⟩,rfl⟩

private theorem can_map {H P D X} (f : ℕ≃ℕ) (fixed:D.map f.toEmbedding=D)
    (rows:∀ A∈H∪P,(A∩D).card≤1 ∨ ∀ z∈D,z∈A ↔ f z∈A) (sub:X⊆D) (can:Can H P X) :
    Can H P (X.map f.toEmbedding) := by
  induction can with
  | stop one => exact .stop (by rwa [card_map])
  | @step X x y e _ ih =>
    have img : X.map f.toEmbedding⊆D := by rw [←fixed];exact map_subset_map.mpr sub
    have pres (A) (am:A∈H∪P) (big:2≤(A∩X.map f.toEmbedding).card) :
        (∀ z∈D,z∈A ↔ f z∈A) ∧ 2≤(A∩X).card := by
      rcases rows A am with small|ok
      · have b:=card_le_card (inter_subset_inter_left (s:=A) img)
        omega
      · refine ⟨ok,?_⟩
        rw [←map_inter f sub ok,card_map] at big;exact big
    have eligible : Eligible H P (X.map f.toEmbedding) (f x) (f y) := by
      refine ⟨mem_map.mpr ⟨_,e.1,rfl⟩,mem_map.mpr ⟨_,e.2.1,rfl⟩,fun h=>e.2.2.1 (f.injective h),?_,?_⟩
      · intro A am big;obtain ⟨fA,sz⟩:=pres A (mem_union_left _ am) big
        exact (fA _ (sub e.1)).symm.trans ((e.2.2.2.1 _ am sz).trans (fA _ (sub e.2.1)))
      · intro A am big fx;obtain ⟨fA,sz⟩:=pres A (mem_union_right _ am) big
        exact (fA _ (sub e.2.1)).mp (e.2.2.2.2 _ am sz ((fA _ (sub e.1)).mpr fx))
    apply Can.step eligible
    simpa only [map_erase] using ih ((erase_subset ..).trans sub)

private theorem swap_equal {H P D x y} (e:Eligible H P D x y) (rev:Eligible H P D y x)
    (tail:Can H P (D.erase y)) : Can H P (D.erase x) := by
  let f:=Equiv.swap x y
  have fixed:D.map f.toEmbedding=D := by
    ext i
    rw [mem_map]
    constructor
    · rintro ⟨j,jm,rfl⟩
      by_cases a:j=x
      · subst j;simpa [f] using e.2.1
      by_cases b:j=y
      · subst j;simpa [f] using e.1
      simpa [f,Equiv.swap_apply_of_ne_of_ne a b] using jm
    · intro h;refine ⟨f i,?_,by simp [f]⟩
      by_cases a:i=x
      · subst i;simpa [f] using e.2.1
      by_cases b:i=y
      · subst i;simpa [f] using e.1
      simpa [f,Equiv.swap_apply_of_ne_of_ne a b] using h
  have rows (A) (am:A∈H∪P) : (A∩D).card≤1 ∨ ∀ z∈D,z∈A ↔ f z∈A := by
    by_cases small:(A∩D).card≤1
    · exact Or.inl small
    have big:2≤(A∩D).card:=by omega
    have pair:x∈A ↔ y∈A := by
      rcases mem_union.mp am with am|am
      · exact e.2.2.2.1 _ am big
      · exact ⟨e.2.2.2.2 _ am big,rev.2.2.2.2 _ am big⟩
    apply Or.inr;intro z _
    by_cases a:z=x
    · subst z;simpa [f] using pair
    by_cases b:z=y
    · subst z;simpa [f] using pair.symm
    simp [f,Equiv.swap_apply_of_ne_of_ne a b]
  have result:=can_map f fixed rows (erase_subset ..) tail
  simpa only [map_erase,fixed,Equiv.toEmbedding_apply,f,Equiv.swap_apply_right] using result

/-- Every eligible deletion preserves joint feasibility. The two opposing
deletions that cannot commute exchange indistinguishable current taxa. -/
theorem can_delete {H P D x y} (can:Can H P D) (target:Eligible H P D x y) : Can H P (D.erase x) := by
  induction can generalizing x y with
  | stop one =>
    have big:=one_lt_card.mpr ⟨_,target.1,_,target.2.1,target.2.2.1⟩;omega
  | @step D u v first tail ih =>
    by_cases same:u=x
    · subst u;exact tail
    by_cases opposite : y=u ∧ v=x
    · obtain ⟨rfl,rfl⟩:=opposite;exact swap_equal target first tail
    have after {a b c} (ab:Eligible H P D a b) (bc:Eligible H P D b c) (ac:a≠c) :
        Eligible H P (D.erase b) a c :=
      ⟨mem_erase.mpr ⟨ab.2.2.1,ab.1⟩,mem_erase.mpr ⟨bc.2.2.1.symm,bc.2.1⟩,ac,
       (ab.2.2.2.trans bc.2.2.2).restrict (erase_subset ..)⟩
    have unchanged {a b z} (ab:Eligible H P D a b) (an:a≠z) (bn:b≠z) : Eligible H P (D.erase z) a b :=
      ⟨mem_erase.mpr ⟨an,ab.1⟩,mem_erase.mpr ⟨bn,ab.2.1⟩,ab.2.2.1,ab.2.2.2.restrict (erase_subset ..)⟩
    have left : ∃ j,Eligible H P (D.erase u) x j := by
      by_cases link:y=u
      · subst y;exact ⟨v,after target first (fun t=>opposite ⟨rfl,t.symm⟩)⟩
      · exact ⟨y,unchanged target (Ne.symm same) link⟩
    have right : ∃ j,Eligible H P (D.erase x) u j := by
      by_cases link:v=x
      · subst v;exact ⟨y,after first target (fun t=>opposite ⟨t.symm,rfl⟩)⟩
      · exact ⟨v,unchanged first same link⟩
    obtain ⟨j,l⟩:=left;obtain ⟨j',r⟩:=right
    have commute : (D.erase x).erase u=(D.erase u).erase x := by ext i;simp [and_left_comm]
    exact .step r (commute ▸ ih l)

def admissibleTaxa (H P : Hierarchy) (D : Taxa) := D.filter fun x=>∃ y∈D,Eligible H P D x y

def greedy (H P : Hierarchy) : ℕ → Taxa → Bool
  | 0,D => decide (D.card=1)
  | t+1,D => if D.card=1 then true else
      if h:(admissibleTaxa H P D).Nonempty then greedy H P t (D.erase ((admissibleTaxa H P D).min' h)) else false

theorem greedy_iff (H P : Hierarchy) (t : ℕ) (D : Taxa) (ne:D.Nonempty) (cap : D.card ≤ t + 1) :
    greedy H P t D=true ↔ Joint H D P := by
  rw [←can_joint ne]
  induction t generalizing D with
  | zero =>
    have nn:=card_pos.mpr ne;have eq:D.card=1:=by omega
    simp [greedy,eq,Can.stop eq]
  | succ t ih =>
    by_cases one:D.card=1
    · simp [greedy,one,Can.stop one]
    rw [greedy,if_neg one];split_ifs with elig
    · let x := (admissibleTaxa H P D).min' elig
      obtain ⟨xm,y,_,ok⟩:=mem_filter.mp (min'_mem _ elig)
      have sz:=card_erase_of_mem xm
      rw [ih _ ⟨y,mem_erase.mpr ⟨ok.2.2.1.symm,ok.2.1⟩⟩ (by omega)]
      exact ⟨Can.step ok,fun h=>can_delete h ok⟩
    · simp only [Bool.false_eq_true,false_iff]
      intro h;cases h with
      | stop eq=>exact one eq
      | @step _ x y a tail=>exact elig ⟨x,mem_filter.mpr ⟨a.1,y,a.2.1,a⟩⟩

def greedyCover (H : Hierarchy) (D : Taxa) : ℕ → Finset Taxa → Bool
  | 0,P => decide (P=∅)
  | k+1,P => decide (∃ Q∈P.powerset, greedy H Q D.card D=true ∧ greedyCover H D k (P\Q)=true)

theorem greedy_cover (H : Hierarchy) (D : Taxa) (lam:Laminar H) (ne:D.Nonempty) (k : ℕ) (P : Hierarchy) :
    greedyCover H D k P=true ↔ Cover H D P k := by
  induction k generalizing P with
  | zero => exact coverTest_iff H D P 0 ne (valid_exists H lam D ne)
  | succ k ih =>
    rw [greedyCover,decide_eq_true_eq,cover_step H D P k (valid_exists H lam D ne)]
    simp only [mem_powerset]
    exact exists_congr fun Q=>and_congr_right fun _=>and_congr (greedy_iff H Q D.card D ne (by omega)) (ih _)

end CherryPickingCovers
