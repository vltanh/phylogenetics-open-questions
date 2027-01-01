module

public import EditRadius.Explore

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem listsOf_mem {α : Type} [DecidableEq α] {B : Finset α} {x : List α} {d : ℕ} :
    x ∈ listsOf B d ↔ x.length ≤ d ∧ ∀ a ∈ x, a ∈ B := by
  induction d generalizing x with
  | zero => simp [listsOf]; aesop
  | succ d ih =>
    cases x with
    | nil => simp [listsOf]
    | cons a x =>
      rw [listsOf,mem_insert,mem_image]
      simp [ih]
      tauto

theorem listsOf_size {α : Type} [DecidableEq α] (B : Finset α) (d : ℕ) :
    (listsOf B d).card ≤ (B.card+1)^d := by
  induction d with
  | zero => simp [listsOf]
  | succ d ih =>
    rw [listsOf]
    refine (card_insert_le ..).trans (le_trans ?_ (branch_bound _ d))
    apply Nat.add_le_add_right
    refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul_left _ ih

theorem mem_slot {W : Word} {r : ℕ} {K A : Finset ℕ} {s : Slot} :
    s ∈ slotsOf W r K A ↔ (s.mobile,s.address) ∈ labels W r K ∧
    s.width ≤ slotLimit r ∧ s.value.length ≤ slotLimit r ∧ inside A s.value := by
  rcases s with ⟨b,k,n,x⟩
  simp only [slotsOf,mem_image,Prod.exists,mem_product,mem_range,listsOf_mem,Slot.mk.injEq]
  constructor
  · rintro ⟨u,v,l,w,⟨h,h',len,letters⟩,rfl,rfl,rfl,rfl⟩
    exact ⟨h,Nat.lt_succ_iff.mp h',len,letters⟩
  · rintro ⟨tag,width,len,letters⟩
    exact ⟨b,k,n,x,⟨tag,Nat.lt_succ_iff.mpr width,len,letters⟩,rfl,rfl,rfl,rfl⟩

end EditRadius
