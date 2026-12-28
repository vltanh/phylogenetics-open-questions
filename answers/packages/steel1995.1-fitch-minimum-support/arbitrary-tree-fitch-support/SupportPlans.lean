module
public import Mathlib.Tactic

@[expose] public section
namespace FitchExtremum
open Finset

inductive Shape
  | tip
  | fork (left right : Shape)
deriving DecidableEq, Repr

def leaves : Shape → ℕ
  | .tip => 1
  | .fork l r => leaves l + leaves r

theorem leaves_pos (t : Shape) : 0 < leaves t := by
  induction t with | tip => decide | fork l r il ir => simp [leaves]; omega

inductive Coloring (α : Type*) : Shape → Type _
  | tip (x : α) : Coloring α .tip
  | fork {l r} (left : Coloring α l) (right : Coloring α r) : Coloring α (.fork l r)

variable {α : Type*} [DecidableEq α]

def merge (A B : Finset α) := if (A ∩ B).Nonempty then A ∩ B else A ∪ B

def message {t} : Coloring α t → Finset α
  | .tip x => {x}
  | .fork l r => merge (message l) (message r)

def count (a : α) {t} : Coloring α t → ℕ
  | .tip x => if x = a then 1 else 0
  | .fork l r => count a l + count a r

theorem message_nonempty {t} (c : Coloring α t) : (message c).Nonempty := by
  induction c with
  | tip x => exact singleton_nonempty x
  | fork l r il _ => unfold message merge; split <;> first | assumption | exact il.mono subset_union_left

def constant (x : α) : (t : Shape) → Coloring α t
  | .tip => .tip x
  | .fork l r => .fork (constant x l) (constant x r)

@[simp] theorem message_constant (x : α) (t : Shape) : message (constant x t) = {x} := by
  induction t <;> simp_all [constant,message,merge]

@[simp] theorem count_constant_ne {a x : α} (h : x ≠ a) (t : Shape) :
    count a (constant x t) = 0 := by induction t <;> simp_all [constant,count]

/-- A plan retains the target on a pruned subtree. Its indices are the
smallest retained message size for that plan and its number of target tips. -/
inductive Plan (r : ℕ) : Shape → ℕ → ℕ → Prop
  | tip : Plan r .tip 1 1
  | left {l s u k} : Plan r l u k → u < r → Plan r (.fork l s) (u+1) k
  | right {l s v k} : Plan r s v k → v < r → Plan r (.fork l s) (v+1) k
  | both {l s u v k j} : Plan r l u k → Plan r s v j →
      Plan r (.fork l s) (max 1 (u+v-r)) (k+j)

theorem Plan.bounds {r t u k} (hr : 0 < r) (p : Plan r t u k) :
    0 < u ∧ u ≤ r ∧ 0 < k ∧ k ≤ leaves t := by
  induction p with
  | tip => simp [leaves]; omega
  | left h _ ih => simp only [leaves]; omega
  | right h _ ih => simp only [leaves]; omega
  | both l s il ir => simp only [leaves]; omega

/-- Every coloring retaining a has a plan using at most its actual support,
with a message no larger than the literal Fitch message. -/
theorem extract [Fintype α] {a : α} {t : Shape} (c : Coloring α t) (ha : a ∈ message c) :
    ∃ u k, Plan (Fintype.card α) t u k ∧ u ≤ (message c).card ∧ k ≤ count a c := by
  induction c with
  | tip x =>
    have : a=x := mem_singleton.mp ha
    exact ⟨1,1,.tip,by simp [message],by simp [count,this]⟩
  | fork l s il ir =>
    let L := message l
    let R := message s
    change a ∈ merge L R at ha
    change ∃ _ _, _ ∧ _ ≤ (merge L R).card ∧ _ ≤ count a l + count a s
    by_cases h : (L ∩ R).Nonempty
    · simp only [merge,h,↓reduceIte] at ha ⊢
      obtain ⟨u,k,pu,cu,ck⟩ := il (mem_inter.mp ha).1
      obtain ⟨v,j,pv,cv,cj⟩ := ir (mem_inter.mp ha).2
      have := card_union_add_card_inter L R
      have := card_le_univ (L ∪ R)
      have := h.card_pos
      change u ≤ L.card at cu
      change v ≤ R.card at cv
      exact ⟨_,_,.both pu pv,by omega,by omega⟩
    · simp only [merge,h,↓reduceIte] at ha ⊢
      have hd := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
      have len := card_union_of_disjoint hd
      have lim := card_le_univ (L ∪ R)
      have cp : 0 < L.card := (message_nonempty l).card_pos
      have cq : 0 < R.card := (message_nonempty s).card_pos
      rcases mem_union.mp ha with al|ar
      · obtain ⟨u,k,pu,cu,ck⟩ := il al
        change u ≤ L.card at cu
        exact ⟨_,_,.left pu (by omega),by omega,by omega⟩
      · obtain ⟨v,j,pv,cv,cj⟩ := ir ar
        change v ≤ R.card at cv
        exact ⟨_,_,.right pv (by omega),by omega,by omega⟩

/-- Two target-containing child messages can realize any prescribed minimal intersection. -/
private theorem extend_sides [Fintype α] {S : Finset α} {u v : ℕ}
    (su : S.card ≤ u) (sv : S.card ≤ v) (capacity : u+v ≤ Fintype.card α+S.card) :
    ∃ L R : Finset α, S ⊆ L ∧ S ⊆ R ∧ L.card=u ∧ R.card=v ∧ L ∩ R=S := by
  have sc : Sᶜ.card = Fintype.card α - S.card := card_compl S
  obtain ⟨A,ha,ca⟩ := exists_subset_card_eq (s:=Sᶜ) (n:=u-S.card) (by omega)
  obtain ⟨B,hb,cb⟩ := exists_subset_card_eq (s:=Sᶜ \ A) (n:=v-S.card) (by rw [card_sdiff_of_subset ha]; omega)
  have da : Disjoint S A := disjoint_left.mpr (fun _ h k => mem_compl.mp (ha k) h)
  have db : Disjoint S B := disjoint_left.mpr (fun _ h k => mem_compl.mp (mem_sdiff.mp (hb k)).1 h)
  have ab : Disjoint A B := disjoint_left.mpr (fun _ h k => (mem_sdiff.mp (hb k)).2 h)
  refine ⟨S∪A,S∪B,subset_union_left,subset_union_left,?_,?_,?_⟩
  · rw [card_union_of_disjoint da]; omega
  · rw [card_union_of_disjoint db]; omega
  · ext x; simp only [mem_inter,mem_union]
    exact ⟨fun ⟨l,r⟩ => l.elim id (fun ax => r.elim id (fun bx => (disjoint_left.mp ab ax bx).elim)),
      fun h => ⟨Or.inl h,Or.inl h⟩⟩

private theorem remove_other {a : α} {S : Finset α} (_ha : a ∈ S) (two : 1 < S.card) :
    ∃ b ∈ S, b ≠ a := by
  by_contra! h
  have sub : S ⊆ {a} := fun x hx => mem_singleton.mpr (h x hx)
  have := card_le_card sub
  simp only [card_singleton] at this
  omega

/-- All canonical plans have literal Fitch colorings for any requested set of the specified size. -/
theorem realize [Fintype α] (a : α) {t u k} (p : Plan (Fintype.card α) t u k)
    (S : Finset α) (ha : a ∈ S) (hs : S.card=u) :
    ∃ c : Coloring α t, message c=S ∧ count a c=k := by
  have hr : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  induction p generalizing S with
  | tip =>
    obtain ⟨x,e⟩ := card_eq_one.mp hs
    subst S
    have := mem_singleton.mp ha
    subst x
    exact ⟨.tip a,rfl,by simp [count]⟩
  | @left l s u k p _ ih =>
    have := p.bounds hr
    obtain ⟨b,hb,ne⟩ := remove_other ha (by omega)
    obtain ⟨c,e,v⟩ := ih (S.erase b) (mem_erase.mpr ⟨ne.symm,ha⟩) (by rw [card_erase_of_mem hb]; omega)
    refine ⟨.fork c (constant b s),?_,by simp [count,v,ne]⟩
    simp [message,merge,e,insert_erase hb]
  | @right l s v k p _ ih =>
    have := p.bounds hr
    obtain ⟨b,hb,ne⟩ := remove_other ha (by omega)
    obtain ⟨c,e,val⟩ := ih (S.erase b) (mem_erase.mpr ⟨ne.symm,ha⟩) (by rw [card_erase_of_mem hb]; omega)
    refine ⟨.fork (constant b l) c,?_,by simp [count,val,ne]⟩
    simp [message,merge,e,insert_erase hb]
  | @both l s u v k j p q il ir =>
    obtain ⟨_,ul,_,_⟩ := p.bounds hr
    obtain ⟨_,vl,_,_⟩ := q.bounds hr
    obtain ⟨L,R,sl,sr,el,er,e⟩ := extend_sides (S:=S) (u:=u) (v:=v)
      (by omega) (by omega) (by omega)
    obtain ⟨cl,ml,vl⟩ := il L (sl ha) el
    obtain ⟨cr,mr,vr⟩ := ir R (sr ha) er
    exact ⟨.fork cl cr,by simp [message,merge,ml,mr,e,show S.Nonempty from ⟨a,ha⟩],by simp [count,vl,vr]⟩

theorem singleton_iff [Fintype α] (a : α) (t : Shape) (budget : ℕ) :
    (∃ c : Coloring α t, message c={a} ∧ count a c ≤ budget) ↔
      ∃ k ≤ budget, Plan (Fintype.card α) t 1 k := by
  constructor
  · rintro ⟨c,e,v⟩
    obtain ⟨u,k,p,hu,hk⟩ := extract c (e ▸ mem_singleton_self a)
    have hr := Fintype.card_pos_iff.mpr (show Nonempty α from ⟨a⟩)
    have := p.bounds hr
    rw [e,card_singleton] at hu
    obtain rfl : u=1 := by omega
    exact ⟨k,hk.trans v,p⟩
  · rintro ⟨k,hk,p⟩
    obtain ⟨c,e,v⟩ := realize a p {a} (mem_singleton_self a) (card_singleton a)
    exact ⟨c,e,v ▸ hk⟩

end FitchExtremum
