module

public import SplitRecall.Defs

open scoped Classical

@[expose] public section

namespace SplitRecall.Latent

open Finset



variable {h : ℕ} {A : Type*}


def top (h : ℕ) : Address h := ⟨⟨0,by omega⟩,⟨0,by simp⟩⟩

def bottom {h : ℕ} (i : Fin (2^h)) : Address h := ⟨Fin.last h,i⟩

def prepend (b : Bool) (j : Address h) : Address (h+1) :=
  ⟨j.1.succ,⟨(if b then 2^j.1.val else 0) + j.2.val,by
    rw [Fin.val_succ,pow_succ]; split <;> omega⟩⟩

def parentIdx : Address h → Option (Address h)
  | ⟨⟨0,_⟩,_⟩ => none
  | ⟨⟨d+1,k⟩,i⟩ => some ⟨⟨d,by omega⟩,⟨i.val / 2,by
      have m : i.val < 2^(d+1) := i.isLt
      have m' := m.trans_eq (pow_succ 2 d); change _ < 2^d; omega⟩⟩

def above (z : A) (x : Address h → A) (j : Address h) : A :=
  (parentIdx j).elim z x

theorem above_prepend (z : A) (x : Address (h+1) → A) (b : Bool) (i : Address h) :
    above z x (prepend b i) = above (x (top (h+1))) (x ∘ prepend b) i := by
  rcases i with ⟨⟨_|d,k⟩,i⟩
  · have g : i.val < 1 := i.isLt
    rcases i with ⟨_|i,k⟩
    · cases b <;> simp only [above,prepend,parentIdx,top,Option.elim,Fin.succ] <;> rfl
    simp at g
  · simp [above,parentIdx,prepend,pow_succ]
    congr 2
    apply Fin.ext; simp; split <;> omega

def idx (h : ℕ) : Unit ⊕ (Address h ⊕ Address h) → Address (h+1)
  | .inl _ => top _
  | .inr (.inl j) => prepend false j
  | .inr (.inr j) => prepend true j

theorem idx_sur (h : ℕ) : Function.Surjective (idx h) := by
  rintro ⟨⟨_|d,k⟩,i⟩
  · exact ⟨.inl (),congrArg (Sigma.mk (⟨0,by omega⟩ : Fin (h+2))) (Fin.ext (by have q : i.val < 1 := i.isLt; simp; omega))⟩
  have m : i.val < 2^(d+1) := i.isLt
  have m' := m.trans_eq (pow_succ 2 d)
  let j : Fin (h+1) := ⟨d,by omega⟩
  by_cases g : i.val < 2^d
  · refine ⟨.inr (.inl ⟨j,⟨_,g⟩⟩),?_⟩
    exact congrArg (Sigma.mk j.succ) (Fin.ext (zero_add i.val))
  refine ⟨.inr (.inr ⟨j,⟨i.val-2^d,by unfold j; simp; omega⟩⟩),?_⟩
  exact congrArg (Sigma.mk j.succ) (Fin.ext (Nat.add_sub_of_le (le_of_not_gt g)))

theorem idx_card (h : ℕ) : Fintype.card (Unit ⊕ (Address h ⊕ Address h)) =
    Fintype.card (Address (h+1)) := by
  simp only [Fintype.card_sum,Fintype.card_unit,Address,Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_succ (fun i : Fin (h+1+1) => 2^i.val)]
  simp [pow_succ,← Finset.sum_mul]; ring

noncomputable def idxEquiv (h : ℕ) : Unit ⊕ (Address h ⊕ Address h) ≃ Address (h+1) :=
  Equiv.ofBijective (idx h) ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨idx_sur h,idx_card h⟩)

end SplitRecall.Latent
