module
public import StackOrientation.Basic
@[expose] public noncomputable section
namespace StackOrientation
open Finset

def base (n : ℕ) (A : Finset Arc) : Graph :=
  ⟨Icc 1 n,insert (1,2) (A.filter fun a => 0 < a.1)⟩

def outdeg (A : Finset Arc) (v : ℕ) := (A.filter fun a => a.1 = v).card

structure Pattern (n : ℕ) (A : Finset Arc) : Prop where
  large : 2 ≤ n
  rise : ∀ a ∈ A, a.1 < a.2 ∧ a.2 ≤ n
  start : ∀ v, (0,v) ∈ A ↔ v = 1 ∨ v = 2
  gap : (1,2) ∉ A
  sizes : ∀ v ∈ Icc 1 n,
    ((parents A v).card = 1 ∧ (outdeg A v = 2 ∨ outdeg A v = 0)) ∨
    ((parents A v).card = 2 ∧ outdeg A v = 1)
  tip : ∃ v ∈ Icc 1 n, outdeg A v = 0
  free : ∀ a ∈ A, (parents A a.1).card = 2 → (parents A a.2).card ≠ 2

variable {n : ℕ} {A : Finset Arc}

theorem out_card (A : Finset Arc) (v : ℕ) :
    outdeg A v = ((A.filter fun a => a.1 = v).image Prod.snd).card := by
  symm
  apply card_image_of_injOn
  intro x hx y hy heq
  exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) heq

theorem out_one {v x : ℕ} (h : ∀ w, (v,w) ∈ A ↔ w = x) : outdeg A v = 1 := by
  rw [out_card,show ((A.filter fun a => a.1 = v).image Prod.snd) = {x} by
    ext w; simp [mem_image,h],card_singleton]

theorem out_two {v x y : ℕ} (ne : x ≠ y) (h : ∀ w, (v,w) ∈ A ↔ w = x ∨ w = y) :
    outdeg A v = 2 := by
  rw [out_card,show ((A.filter fun a => a.1 = v).image Prod.snd) = {x,y} by
    ext w; simp [mem_image,h]]
  simp [ne]

theorem out_none {v : ℕ} (h : ∀ w, (v,w) ∉ A) : outdeg A v = 0 := by
  rw [out_card,show ((A.filter fun a => a.1 = v).image Prod.snd) = ∅ by
    ext w; simp [mem_image,h],card_empty]

theorem in_one {v x : ℕ} (h : ∀ w, (w,v) ∈ A ↔ w = x) : (parents A v).card = 1 := by
  rw [show parents A v = {x} by ext w; rw [mem_par,h,mem_singleton],card_singleton]

theorem in_two {v x y : ℕ} (ne : x ≠ y) (h : ∀ w, (w,v) ∈ A ↔ w = x ∨ w = y) :
    (parents A v).card = 2 := by
  rw [show parents A v = {x,y} by ext w; simp [mem_par,h]]
  simp [ne]

theorem in_none {v : ℕ} (h : ∀ w, (w,v) ∉ A) : (parents A v).card = 0 := by
  rw [show parents A v = ∅ by ext w; simp [mem_par,h],card_empty]

theorem cut_connected {H : Graph} {U : Finset ℕ} (u : U.Nonempty)
    (h : ∀ S : Finset ℕ, S ⊆ U → (∀ x ∈ U, ∀ y ∈ U, edge x y ∈ H.edges → (x ∈ S ↔ y ∈ S)) →
      ∀ x ∈ U, ∀ y ∈ U, x ∈ S ↔ y ∈ S) : ConnectedOn H U := by
  refine ⟨u,?_⟩
  intro S sub non ne
  by_contra! no
  have cl (x) (hx : x ∈ U) (y) (hy : y ∈ U) (a : edge x y ∈ H.edges) : x ∈ S ↔ y ∈ S := by
    constructor
    · exact fun l => by_contra fun r => no x l y hy r a
    exact fun l => by_contra fun r => no y l x hx r ((edge_comm ..) ▸ a)
  obtain ⟨x,hx⟩ := non
  exact ne (Subset.antisymm sub fun y hy => (h S sub cl x (sub hx) y hy).mp hx)

namespace Pattern
variable (p : Pattern n A)
include p

theorem basic : Simple (base n A) := by
  intro a ha
  rcases mem_insert.mp ha with rfl|h
  · simp [base,p.large,show 1 ≤ n by have := p.large; omega]
  obtain ⟨m,lo⟩ := mem_filter.mp h
  obtain ⟨lt,hi⟩ := p.rise a m
  exact ⟨mem_Icc.mpr ⟨lo,lt.le.trans hi⟩,mem_Icc.mpr ⟨lo.trans lt,hi⟩,lt⟩

theorem restored : split (base n A) (1,2) 0 = (⟨Icc 0 n,A⟩ : Graph) := by
  have v : insert 0 (Icc 1 n) = Icc 0 n := by
    ext i; simp; omega
  have ed : insert (edge 1 0) (insert (edge 2 0) ((base n A).edges.erase (1,2))) = A := by
    ext ⟨u,w⟩
    simp only [base,show edge 1 0 = (0,1) by decide,show edge 2 0 = (0,2) by decide,
      mem_insert,mem_erase,mem_filter,Prod.mk.injEq]
    by_cases z : u = 0
    · simp [z,p.start]
    have pos := Nat.pos_of_ne_zero z
    have := p.gap
    grind
  unfold split
  rw [show insert 0 (base n A).vertices = Icc 0 n from v,ed]

theorem root_zero : (parents A 0).card = 0 := by
  apply in_none
  intro u a
  exact Nat.not_lt_zero _ (p.rise _ a).1

theorem simple_H : Simple ⟨Icc 0 n,A⟩ := by
  rw [←p.restored]
  exact split_simple p.basic (mem_insert_self ..) (by simp [base])

theorem orient : oriented (split (base n A) (1,2) 0) 0 A := by
  rw [p.restored]
  have s := p.simple_H
  refine ⟨fun a ha => by rw [s.canon ha]; exact ha,?_,?_,id,fun a h => (p.rise a h).1⟩
  · intro a h
    refine ⟨.inl h,fun k => ?_⟩
    exact (p.rise a h).1.asymm (p.rise _ k.2).1
  intro v hv
  rw [allowed]
  split
  next z => subst v; exact p.root_zero
  next nz =>
    have d := p.sizes v (mem_Icc.mpr ⟨Nat.pos_of_ne_zero nz,(mem_Icc.mp hv).2⟩)
    have bound (h : v ∈ leaves ⟨Icc 0 n,A⟩) : (parents A v).card ≤ 1 := by
      have adj1 := (mem_filter.mp h).2
      have sub : parents A v ⊆ adj ⟨Icc 0 n,A⟩ v := by
        intro u hu
        have k := mem_par.mp hu
        refine mem_filter.mpr ⟨(s _ k).1,?_⟩
        rw [edge_comm,s.canon (e:=(u,v)) k]
        exact k
      exact (card_le_card sub).trans adj1.le
    split
    next leaf => have := bound leaf; omega
    omega

theorem degree (v) (hv : v ∈ Icc 1 n) :
    (adj (base n A) v).card = (parents A v).card + outdeg A v := by
  have d := arc_degrees (split_simple p.basic (mem_insert_self (1,2) _) (r:=0)
    (by simp [base])) p.orient v
  rw [split_degrees p.basic (mem_insert_self ..) (by simp [base]),ite_eq_right
    (Nat.ne_of_gt (mem_Icc.mp hv).1)] at d
  exact d.symm

theorem leaf_iff (v) : v ∈ leaves (base n A) ↔ v ∈ Icc 1 n ∧ outdeg A v = 0 := by
  rw [leaves,mem_filter]
  by_cases h : v ∈ Icc 1 n
  · rw [p.degree v h]
    have := p.sizes v h
    change (v ∈ Icc 1 n ∧ _) ↔ _
    simp only [h,true_and]
    omega
  simp [base,h]

theorem binary : Binary (base n A) := by
  have hi := p.large
  have l : 1 ∈ (base n A).vertices := by simp [base]; omega
  obtain ⟨v,hv,tip⟩ := p.tip
  refine ⟨p.basic,cut_connected ⟨1,l⟩ ?_,⟨v,(p.leaf_iff v).mpr ⟨hv,tip⟩⟩,?_⟩
  · intro S _ cl
    have same (x) (hx : x ∈ (base n A).vertices) : x ∈ S ↔ 1 ∈ S := by
      induction x using Nat.strong_induction_on with
      | ind x ih =>
        have d := p.sizes x hx
        have pos : 0 < (parents A x).card := by omega
        obtain ⟨y,hy⟩ := card_pos.mp pos
        have a := mem_par.mp hy
        obtain ⟨lt,_⟩ := p.rise _ a
        by_cases z : y = 0
        · subst y
          rcases (p.start _).mp a with rfl|rfl
          · rfl
          exact (cl _ l _ hx (by simp [base,edge])).symm
        have yg : y ∈ (base n A).vertices :=
          mem_Icc.mpr ⟨Nat.pos_of_ne_zero z,lt.le.trans (mem_Icc.mp hx).2⟩
        have m : (y,x) ∈ (base n A).edges :=
          mem_insert_of_mem (mem_filter.mpr ⟨a,Nat.pos_of_ne_zero z⟩)
        have e : edge y x ∈ (base n A).edges := by rw [p.basic.canon (e:=(y,x)) m]; exact m
        exact (cl _ yg _ hx e).symm.trans (ih y lt yg)
    exact fun a u b v => (same _ u).trans (same _ v).symm
  intro x h
  rw [p.degree x h]
  have := p.sizes x h
  omega

theorem zero_stacks : «stacks» A = 0 := by
  rw [«stacks»,card_eq_zero,filter_eq_empty_iff]
  exact fun a ha h => p.free a ha h.1 h.2

theorem admissible : Admits (base n A) 0 0 :=
  ⟨(1,2),mem_insert_self ..,A,p.orient,p.zero_stacks.le⟩

end Pattern
end StackOrientation
