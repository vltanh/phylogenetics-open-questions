module

public import MaximumWidth.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Data.Multiset.Replicate

@[expose] public section
namespace MaximumWidth

/-- Componentwise inequalities sum, with equality precisely when every term is equal. -/
theorem multiset_additivity {α : Type*} (xs : Multiset α) (f g : α → ℕ)
    (pointwise : ∀ x∈xs, f x≤g x) :
    (xs.map f).sum≤(xs.map g).sum ∧
      ((xs.map f).sum=(xs.map g).sum ↔ ∀ x∈xs, f x=g x) := by
  induction xs using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    have fx := pointwise x (by simp)
    have all := fun y hy => pointwise y (Multiset.mem_cons_of_mem hy)
    have ⟨lo,eq⟩ := ih all
    simp only [Multiset.map_cons,Multiset.sum_cons]
    refine ⟨by omega,?_⟩
    constructor
    · intro total y hy
      have head : f x=g x := by omega
      have tail := eq.mp (by omega)
      rcases Multiset.mem_cons.mp hy with rfl | mem
      · exact head
      · exact tail y mem
    · intro both
      have left := both x (by simp)
      have right := eq.mpr (fun y hy => both y (Multiset.mem_cons_of_mem hy))
      rw [left,right]

theorem sum_constants {α : Type*} (xs : Multiset α) (c : ℕ) :
    (xs.map fun _ => c).sum=xs.card*c := by
  induction xs using Multiset.induction_on with
  | empty => simp
  | cons x xs ih => simp [Nat.succ_mul,Nat.add_comm]

theorem general_leaves_pos (h : ℕ) (t : Rooted h) : 0<leafCount h t := by
  induction h with
  | zero => exact Nat.one_pos
  | succ h ih =>
    cases t with
    | inl x => exact Nat.one_pos
    | inr c =>
      let constOne : Rooted h → ℕ := fun _=>1
      have low := (multiset_additivity c.val constOne (leafCount h)
        (fun x _ => ih x)).1
      have c2 := c.property
      rw [sum_constants,Nat.mul_one] at low
      change 0<(c.val.map (leafCount h)).sum
      omega

theorem general_fork_leaves (h : ℕ) (c : {xs : Multiset (Rooted h) // 2≤xs.card}) :
    2≤leafCount (h+1) (.inr c) := by
  let constOne : Rooted h → ℕ := fun _=>1
  have low := (multiset_additivity c.val constOne (leafCount h)
    (fun x _ => general_leaves_pos h x)).1
  rw [sum_constants,Nat.mul_one] at low
  exact c.property.trans low

/-- At every depth, maximum possible occupancy uses all leaves at that single depth. -/
theorem general_level (h : ℕ) (t : Rooted h) (d : ℕ) :
    generalWidth h t d≤leafCount h t ∧
      (generalWidth h t d=leafCount h t ↔ EqualDepth h t d) := by
  induction h generalizing d with
  | zero => cases d <;> simp [generalWidth,leafCount,EqualDepth]
  | succ h ih =>
    cases t with
    | inl t => cases d <;> simp [generalWidth,leafCount,EqualDepth]
    | inr c =>
      cases d with
      | zero =>
        have two := general_fork_leaves h c
        simpa [generalWidth,EqualDepth] using
          (show 1≤leafCount (h+1) (.inr c) ∧ 1≠leafCount (h+1) (.inr c) by omega)
      | succ d =>
        have sum := multiset_additivity c.val (fun x => generalWidth h x d)
          (leafCount h) (fun x _ => (ih x d).1)
        change (c.val.map (fun x => generalWidth h x d)).sum≤(c.val.map (leafCount h)).sum ∧
          ((c.val.map (fun x => generalWidth h x d)).sum=(c.val.map (leafCount h)).sum ↔
            ∀ x∈c.val, EqualDepth h x d)
        exact ⟨sum.1,sum.2.trans (by
          constructor
          · exact fun h x mem => (ih x d).2.mp (h x mem)
          · exact fun h x mem => (ih x d).2.mpr (h x mem))⟩

/-- An equidepth tree at depth d has at least 2^d leaves. -/
theorem equal_depth_order (h : ℕ) (t : Rooted h) (d : ℕ) (all : EqualDepth h t d) :
    d≤h ∧ 2^d≤leafCount h t := by
  induction h generalizing d with
  | zero =>
    have zero : d=0 := all
    simp [zero,leafCount]
  | succ h ih =>
    cases t with
    | inl t =>
      have zero : d=0 := all
      simp [zero,leafCount]
    | inr c =>
      cases d with
      | zero => exact False.elim all
      | succ d =>
        have child : ∀ x∈c.val, d≤h ∧ 2^d≤leafCount h x :=
          fun x mem => ih x d (all x mem)
        have ne : c.val ≠ 0 := by
          intro h
          have two := c.property
          rw [h,Multiset.card_zero] at two
          omega
        obtain ⟨x, mem⟩ := Multiset.exists_mem_of_ne_zero ne
        refine ⟨Nat.succ_le_succ (child x mem).1,?_⟩
        let constant : Rooted h → ℕ := fun _ => 2^d
        have lo := (multiset_additivity c.val constant (leafCount h)
          (fun x hx => (child x hx).2)).1
        rw [sum_constants] at lo
        have order := Nat.mul_le_mul_right (2^d) c.property
        simpa [pow_succ,Nat.mul_comm,leafCount] using order.trans lo

theorem equal_depth_unique (h : ℕ) (t : Rooted h) (d e : ℕ)
    (first : EqualDepth h t d) (second : EqualDepth h t e) : d=e := by
  induction h generalizing d e with
  | zero => exact first.trans second.symm
  | succ h ih =>
    cases t with
    | inl u => exact first.trans second.symm
    | inr c =>
      cases d with
      | zero => exact False.elim first
      | succ d =>
        cases e with
        | zero => exact False.elim second
        | succ e =>
          have ne : c.val ≠ 0 := by
            intro z
            have two := c.property
            rw [z,Multiset.card_zero] at two
            omega
          obtain ⟨x, mem⟩ := Multiset.exists_mem_of_ne_zero ne
          exact congrArg Nat.succ (ih x d e (first x mem) (second x mem))

theorem general_peak (h : ℕ) (t : Rooted h) :
    generalPeak h t≤leafCount h t ∧
      (generalPeak h t=leafCount h t ↔ ∃ d≤h, EqualDepth h t d) := by
  have bound : generalPeak h t≤leafCount h t :=
    Finset.sup_le (fun d _ => (general_level h t d).1)
  have ne : (Finset.range (h+1)).Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨d,dm,de⟩ := Finset.exists_mem_eq_sup _ ne (generalWidth h t)
  refine ⟨bound,?_⟩
  constructor
  · intro eq
    exact ⟨d,by simpa using dm,(general_level h t d).2.mp (de.symm.trans eq)⟩
  · rintro ⟨d,small,eqd⟩
    have attained := (general_level h t d).2.mpr eqd
    have le : generalWidth h t d≤generalPeak h t :=
      Finset.le_sup (f := generalWidth h t) (Finset.mem_range.mpr (by omega))
    omega

theorem arbitrary_maximum (n : ℕ) (positive : 0<n) :
    (∃ (h : ℕ) (t : Rooted h), leafCount h t=n ∧ generalPeak h t=n) ∧
      ∀ (h : ℕ) (t : Rooted h), leafCount h t=n → generalPeak h t≤n := by
  refine ⟨?_,fun h t size => (general_peak h t).1.trans_eq size⟩
  by_cases one : n=1
  · subst n
    exact ⟨0,(),rfl,by decide +kernel⟩
  · let star : Rooted 1 :=
      .inr ⟨Multiset.replicate n (),by
        change 2≤(Multiset.replicate n (() : Unit)).card
        rw [Multiset.card_replicate]
        omega⟩
    have sn : leafCount 1 star=n := by
      change ((Multiset.replicate n ()).map (leafCount 0)).sum=n
      change ((Multiset.replicate n ()).map (fun _ => 1)).sum=n
      rw [sum_constants, Multiset.card_replicate, Nat.mul_one]
    have dep : EqualDepth 1 star 1 := fun _ _ => rfl
    exact ⟨1,star,sn,((general_peak 1 star).2.mpr ⟨1,le_rfl,dep⟩).trans sn⟩

end MaximumWidth
