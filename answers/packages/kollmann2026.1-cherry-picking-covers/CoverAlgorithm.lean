import CherryPickingCovers

namespace CherryPickingCovers
open Finset

/-- After leaves outside D have been eliminated, these are the original demands
on the currently retained tree. The tests include empty and singleton traces. -/
def Tight (s : List Step) (A : Taxa) := A.card≤within s A+1

theorem tight_iff {H D s} (ok:Valid H D s) (A : Taxa) (sub:A⊆D) :
    Tight s A ↔ (run H s A).card≤1 := by
  by_cases nn:A.Nonempty
  · have lower:=card_pos.mpr (run_nonempty H s nn)
    have upper:=within_forest ok A nn
    rw [show (run H s A).card≤1 ↔ (run H s A).card=1 by omega,reduces_iff ok A nn sub]
    unfold Tight;omega
  · have emp:=not_nonempty_iff_eq_empty.mp nn
    have ss:=run_sub H s A
    rw [emp,subset_empty] at ss
    simp [Tight,emp,ss]

def Joint (H : Hierarchy) (D : Taxa) (P : Finset Taxa) :=
  ∃ s:List Step,Valid H D s ∧ ∀ A∈P, Tight s (A∩D)

def safe (P : Finset Taxa) (D : Taxa) (x y : ℕ) :=
  ∀ A∈P,x∈A → 2≤(A∩D).card → y∈A

private theorem trace_erase {D A : Taxa} {x : ℕ} : A∩D.erase x=(A∩D).erase x := by ext i;simp [and_left_comm]

private theorem tight_step {H D s x y} (ch:Cherry H D x y) (tail:Valid H (D.erase x) s) (A : Taxa) :
    Tight ((x,y)::s) (A∩D) ↔
      (x∈A → 2≤(A∩D).card → y∈A) ∧ Tight s (A∩D.erase x) := by
  let B:=A∩D
  have erased : within s (B.erase x)=within s B := by
    unfold within;apply List.countP_congr
    intro e m;obtain ⟨a,b⟩:=valid_endpoints tail m
    simp [mem_erase,(mem_erase.mp a).1,(mem_erase.mp b).1]
  rw [trace_erase];change Tight ((x,y)::s) B ↔ (x∈A → 2≤B.card → y∈A) ∧ Tight s (B.erase x)
  unfold Tight
  rw [erased]
  by_cases ax:x∈A
  · have bx:x∈B:=mem_inter.mpr ⟨ax,ch.1⟩
    rw [card_erase_of_mem bx]
    by_cases ay:y∈A
    · have b:y∈B:=mem_inter.mpr ⟨ay,ch.2.1⟩
      have count : within ((x,y)::s) B=within s B+1 := by simp [within,List.countP_cons,bx,b]
      rw [count];simp only [ay,implies_true,true_and];omega
    · have b:y∉B:=fun h=>ay (mem_inter.mp h).1
      have count : within ((x,y)::s) B=within s B := by simp [within,List.countP_cons,b]
      rw [count];simp only [ax,ay,true_implies,imp_false]
      by_cases ne:(B.erase x).Nonempty
      · have h:=within_forest tail _ ne;rw [erased,card_erase_of_mem bx] at h
        have sz:=card_pos.mpr ne;rw [card_erase_of_mem bx] at sz
        omega
      · have z:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)
        rw [card_erase_of_mem bx] at z;omega
  · have bx:x∉B:=fun h=>ax (mem_inter.mp h).1
    simp only [ax,false_implies,true_and,erase_eq_of_not_mem bx]
    simp [within,List.countP_cons,bx]

/-- A taxon can be deleted toward a cherry partner only when every surviving
demand that still needs another taxon contains that partner. -/
theorem joint_step {H D P} (many : 2≤Finset.card D) :
    Joint H D P ↔ ∃ x∈D,∃ y∈D,Cherry H D x y ∧ safe P D x y ∧ Joint H (D.erase x) P := by
  constructor
  · rintro ⟨s,ok,each⟩
    cases ok with
    | stop h => omega
    | @pick _ s x y ch tail =>
      exact ⟨x,ch.1,y,ch.2.1,ch,fun A h=>(tight_step ch tail A).mp (each A h) |>.1,s,tail,
        fun A h=>(tight_step ch tail A).mp (each A h) |>.2⟩
  · rintro ⟨x,_,y,_,ch,sa,s,tail,each⟩
    exact ⟨_,.pick ch tail,fun A h=>(tight_step ch tail A).mpr ⟨sa A h,each A h⟩⟩

/-- Fuel is the number of remaining leaves; each state has at most #D²
transitions and all transition destinations have one fewer leaf. -/
def possible (H : Hierarchy) (P : Finset Taxa) : ℕ → Taxa → Bool
  | 0,D => decide (D.card=1)
  | i+1,D => decide (D.card=1 ∨ ∃ x∈D, ∃ y∈D, Cherry H D x y ∧
      (∀ A∈P,x∈A → 2≤(A∩D).card → y∈A) ∧ possible H P i (D.erase x)=true)

private theorem singleton_joint (H : Hierarchy) (P : Finset Taxa) {D : Taxa} (one:D.card=1) : Joint H D P := by
  refine ⟨[],.stop one,fun A _=>?_⟩
  have z:=card_le_card (show A∩D⊆D from inter_subset_right)
  simpa [Tight,within,one] using z

theorem possible_iff (H : Hierarchy) (P : Finset Taxa) (i : ℕ) (D : Taxa)
    (ne:D.Nonempty) (fuel : D.card ≤ i + 1) : possible H P i D=true ↔ Joint H D P := by
  induction i generalizing D with
  | zero =>
    have po:=card_pos.mpr ne
    have one:D.card=1:=by omega
    simp [possible,one,singleton_joint H P one]
  | succ i ih =>
    by_cases one:D.card=1
    · simp [possible,one,singleton_joint H P one]
    have po:=card_pos.mpr ne
    have many:2≤D.card:=by omega
    rw [joint_step many,possible,decide_eq_true_eq,or_iff_right one]
    apply exists_congr;intro x;apply and_congr_right;intro hx
    apply exists_congr;intro y;apply and_congr_right;intro _
    apply and_congr_right;intro _
    have b:=card_erase_of_mem hx
    exact and_congr Iff.rfl (ih (D.erase x) (card_pos.mp (by omega)) (by omega))

/-- Each requested restriction is reduced to at most one surviving taxon.
The list can have fewer than k sequences, including when P is empty. -/
def Cover (H : Hierarchy) (D : Taxa) (P : Finset Taxa) (k : ℕ) := ∃ S:List (List Step),
  S.length≤k ∧ (∀ s∈S,Valid H D s) ∧ ∀ A∈P,∃ s∈S,(run H s (A∩D)).card≤1

def coverTest (H : Hierarchy) (D : Taxa) : ℕ → Finset Taxa → Bool
  | 0,P => decide (P=∅)
  | k+1,P => decide (∃ Q∈P.powerset, possible H Q D.card D=true ∧ coverTest H D k (P\Q)=true)

theorem cover_step (H : Hierarchy) (D : Taxa) (P : Finset Taxa) (k : ℕ) (full:∃ s,Valid H D s) :
    Cover H D P (k+1) ↔ ∃ Q⊆P,Joint H D Q ∧ Cover H D (P\Q) k := by
  classical
  constructor
  · rintro ⟨seq,len,valid,each⟩
    cases seq with
    | nil =>
      obtain ⟨s,vs⟩:=full
      refine ⟨∅,empty_subset _,⟨s,vs,by simp⟩,[],by simp,by simp,?_⟩
      simpa using each
    | cons s ss =>
      have vs:=valid s (by simp)
      let Q:=P.filter fun A=>(run H s (A∩D)).card≤1
      refine ⟨Q,filter_subset ..,⟨s,vs,fun A h=>(tight_iff vs _ inter_subset_right).mpr (mem_filter.mp h).2⟩,
        ss,by simpa using len,fun t h=>valid t (List.mem_cons_of_mem _ h),?_⟩
      intro A h
      obtain ⟨a,am,no⟩:=each _ (mem_sdiff.mp h).1
      rcases List.mem_cons.mp am with rfl|am
      · exact False.elim ((mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,no⟩))
      · exact ⟨_,am,no⟩
  · rintro ⟨Q,sub,⟨s,vs,good⟩,ss,len,valid,each⟩
    refine ⟨s::ss,by simp;omega,fun t ht=>?_,fun A ha=>?_⟩
    · rcases List.mem_cons.mp ht with rfl|h
      · exact vs
      · exact valid t h
    · by_cases m:A∈Q
      · exact ⟨_,List.mem_cons_self,(tight_iff vs _ inter_subset_right).mp (good _ m)⟩
      · obtain ⟨t,tm,work⟩:=each _ (mem_sdiff.mpr ⟨ha,m⟩)
        exact ⟨_,List.mem_cons_of_mem _ tm,work⟩

/-- Exact decision on the operational phylogeny. Apply to P = all leaf sets of
at least two taxa and take the least accepted budget to obtain its covering number. -/
theorem coverTest_iff (H : Hierarchy) (D : Taxa) (P : Finset Taxa) (k : ℕ) (ne:D.Nonempty)
    (full:∃ s,Valid H D s) : coverTest H D k P=true ↔ Cover H D P k := by
  induction k generalizing P with
  | zero =>
    simp only [coverTest,decide_eq_true_eq]
    constructor
    · rintro rfl;exact ⟨[],by simp,by simp,by simp⟩
    · rintro ⟨s,l,valid,each⟩
      have es:s=[]:=List.length_eq_zero_iff.mp (by omega)
      subst s
      by_contra! n
      obtain ⟨A,a⟩:=nonempty_iff_ne_empty.mpr n
      simpa using each A a
  | succ k ih =>
    rw [cover_step H D P k full,coverTest]
    simp only [decide_eq_true_eq,mem_powerset,possible_iff H _ _ D ne (Nat.le_succ _),ih]

end CherryPickingCovers
