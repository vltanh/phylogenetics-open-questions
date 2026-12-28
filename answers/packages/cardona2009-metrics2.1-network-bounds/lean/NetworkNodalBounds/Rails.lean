module

public import NetworkNodalBounds.Graph

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Family
variable {n : ℕ} (p : Fin n ≃ Fin n) {x y z : FamilyVertex n} {i j : Fin n}

abbrev St (n : ℕ) := Fin (n-2)
abbrev root (n : ℕ) : FamilyVertex n := .inl ()
abbrev tip (i : Fin n) : FamilyVertex n := .inr (.inl i)
abbrev A (k : St n) : FamilyVertex n := .inr (.inr (k,0))
abbrev B (k : St n) : FamilyVertex n := .inr (.inr (k,1))
abbrev H (k : St n) : FamilyVertex n := .inr (.inr (k,2))
abbrev R {n : ℕ} (a b : FamilyVertex n) := familyArc a b = true

abbrev first (hn : 3 ≤ n) : St n := ⟨0,by omega⟩
abbrev last (hn : 3 ≤ n) : St n := ⟨n-3,by omega⟩
abbrev left (hn : 3 ≤ n) : Fin n := ⟨0,by omega⟩
abbrev right (hn : 3 ≤ n) : Fin n := ⟨n-1,by omega⟩
abbrev child (k : St n) : Fin n := ⟨k.val+1,by have := k.isLt;omega⟩
abbrev prev (k : St n) (h : 0 < k.val) : St n := ⟨k.val-1,by have := k.isLt;omega⟩

def nextA (hn : 3 ≤ n) (k : St n) : FamilyVertex n :=
  if h : k.val+1 < n-2 then A (n:=n) ⟨k.val+1,h⟩ else tip (left hn)

def nextB (hn : 3 ≤ n) (k : St n) : FamilyVertex n :=
  if h : k.val+1 < n-2 then B (n:=n) ⟨k.val+1,h⟩ else tip (right hn)

def predA (k : St n) := if h : 0 < k.val then A (prev k h) else root n
def predB (k : St n) := if h : 0 < k.val then H (prev k h) else root n

def parentTip (hn : 3 ≤ n) (i : Fin n) : FamilyVertex n :=
  if h : i.val = 0 then A (last hn)
  else if e : i.val = n-1 then H (last hn)
  else B (n:=n) ⟨i.val-1,by omega⟩

theorem forms (v : FamilyVertex n) : v = root n ∨ (∃ i, v = tip i) ∨
    (∃ k, v = A k) ∨ (∃ k, v = B k) ∨ (∃ k, v = H k) := by
  rcases v with ⟨⟩|i|⟨k,l⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨_,rfl⟩)
  fin_cases l
  · exact Or.inr (Or.inr (Or.inl ⟨_,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,rfl⟩)))

theorem out_root (hn : 3 ≤ n) (y : FamilyVertex n) :
    R (root n) y ↔ y = A (first hn) ∨ y = B (first hn) := by
  rcases y with ⟨⟩|i|⟨k,l⟩ <;>
    simp [R,familyArc,A,B,first,Fin.ext_iff,-Fin.val_eq_zero_iff]; omega

theorem out_tip (i : Fin n) (y : FamilyVertex n) : ¬R (tip i) y := by
  rcases y with ⟨⟩|i|⟨k,l⟩ <;> simp [R,familyArc]

theorem out_A (hn : 3 ≤ n) (k : St n) (y : FamilyVertex n) :
    R (A k) y ↔ y = H k ∨ y = nextA hn k := by
  unfold nextA
  have := k.isLt
  rcases y with ⟨⟩|i|⟨k',l⟩ <;> split <;>
    simp [R,familyArc,A,H,tip,left,Fin.ext_iff,-Fin.val_eq_zero_iff] <;> omega

theorem out_B (k : St n) (y : FamilyVertex n) :
    R (B k) y ↔ y = H k ∨ y = tip (child k) := by
  rcases y with ⟨⟩|i|⟨k',l⟩ <;>
    simp [R,familyArc,H,tip,child,Fin.ext_iff,-Fin.val_eq_zero_iff]

theorem out_H (hn : 3 ≤ n) (k : St n) (y : FamilyVertex n) :
    R (H k) y ↔ y = nextB hn k := by
  unfold nextB
  have := k.isLt
  rcases y with ⟨⟩|i|⟨k',l⟩ <;> split <;>
    simp [R,familyArc,B,tip,right,Fin.ext_iff,-Fin.val_eq_zero_iff] <;> omega

theorem in_root (x : FamilyVertex n) : ¬R x (root n) := by
  rcases x with ⟨⟩|i|⟨k,l⟩ <;> simp [R,familyArc]

theorem in_A (k : St n) (x : FamilyVertex n) : R x (A k) ↔ x = predA k := by
  unfold predA
  rcases x with ⟨⟩|i|⟨k',l⟩ <;> split <;>
    simp [R,familyArc,A,prev,root,Fin.ext_iff,-Fin.val_eq_zero_iff] <;> omega

theorem in_B (k : St n) (x : FamilyVertex n) : R x (B k) ↔ x = predB k := by
  unfold predB
  rcases x with ⟨⟩|i|⟨k',l⟩ <;> split <;>
    simp [R,familyArc,H,prev,root,Fin.ext_iff,-Fin.val_eq_zero_iff] <;> omega

theorem in_H (k : St n) (x : FamilyVertex n) :
    R x (H k) ↔ x = A k ∨ x = B k := by
  rcases x with ⟨⟩|i|⟨k',l⟩ <;> simp [R,familyArc,A,B,Fin.ext_iff,-Fin.val_eq_zero_iff]; omega

theorem in_tip (hn : 3 ≤ n) (i : Fin n) (x : FamilyVertex n) :
    R x (tip i) ↔ x = parentTip hn i := by
  unfold parentTip
  rcases x with ⟨⟩|j|⟨k,l⟩ <;> split_ifs <;>
    simp [R,familyArc,A,B,H,last,Fin.ext_iff,-Fin.val_eq_zero_iff] <;> omega

end Family

end NetworkNodalBoundsChallenge
