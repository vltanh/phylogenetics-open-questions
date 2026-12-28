module

public import NetworkNodalBounds.RailValid

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Family
variable {n : ℕ} (p : Fin n ≃ Fin n) {x y z : FamilyVertex n} {i j : Fin n}


def sees : FamilyVertex n → Fin n → Prop
  | .inl (), _ => True
  | .inr (.inl i), j => i = j
  | .inr (.inr (k,l)), j =>
      if l.val = 0 then j.val = 0 ∨ k.val + 2 ≤ j.val
      else if l.val = 1 then k.val + 1 ≤ j.val
      else k.val + 2 ≤ j.val

def tail (j : Fin n) : ℕ := if j.val = n-1 then 0 else 1

def cost : FamilyVertex n → Fin n → ℕ
  | .inl (), j =>
      if j.val = 0 then n-1 else if j.val = 1 then 2 else j.val+1+tail j
  | .inr (.inl _), _ => 0
  | .inr (.inr (k,l)), j =>
      if l.val = 0 then
        if j.val = 0 then n-2-k.val else j.val-k.val+tail j
      else if l.val = 1 then 2*(j.val-(k.val+1))+tail j
      else 2*(j.val-(k.val+1))-1+tail j

theorem lower (hn : 3 ≤ n) (hxy : R x y) (h : sees y j) :
    sees x j ∧ cost x j ≤ cost y j + 1 := by
  rcases forms x with rfl|⟨i,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
  · rcases (out_root hn _).mp hxy with rfl|rfl <;>
      simp [root,A,B,first,cost,sees,tail] at * <;> split_ifs <;> omega
  · exact (out_tip _ _ hxy).elim
  · have hk := k.isLt
    rcases (out_A hn _ _).mp hxy with rfl|rfl
    · simp [A,H,cost,sees] at *
      split_ifs <;> omega
    unfold nextA at *
    split at h <;> simp_all [A,cost,sees,tip,Fin.ext_iff,left,-Fin.val_eq_zero_iff] <;>
      split_ifs <;> omega
  · have hk := k.isLt
    rcases (out_B _ _).mp hxy with rfl|rfl
    · simp [B,H,cost,sees] at *
      omega
    simp [B,cost,sees,tip,Fin.ext_iff,child,tail,-Fin.val_eq_zero_iff] at *
    split_ifs <;> omega
  have hk := k.isLt
  obtain rfl := (out_H hn _ _).mp hxy
  unfold nextB at *
  split at h <;> simp_all [B,H,cost,sees,tip,Fin.ext_iff,right,tail,-Fin.val_eq_zero_iff] <;>
    split_ifs <;> omega


theorem next (hn : 3 ≤ n) (h : sees x j) (hx : x ≠ tip j) :
    ∃ y, R x y ∧ sees y j ∧ cost x j = cost y j + 1 := by
  rcases forms x with rfl|⟨i,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
  · by_cases e : j.val = 1
    · refine ⟨_, (out_root hn _).mpr (Or.inr rfl),?_⟩
      simp [cost,sees,tail,e,show 1 ≠ n-1 by omega]
    refine ⟨_,(out_root hn _).mpr (Or.inl rfl),?_⟩
    simp [cost,sees,e]
    split_ifs <;> omega
  · exact (hx (congrArg tip h)).elim
  · have hk := k.isLt
    by_cases e : j.val = k.val + 2
    · refine ⟨_, (out_A hn _ _).mpr (Or.inl rfl),?_⟩
      simp [sees,cost,e]
      omega
    refine ⟨_, (out_A hn _ _).mpr (Or.inr rfl),?_⟩
    unfold nextA
    split <;> simp [A,tip,left,sees,cost,Fin.ext_iff,-Fin.val_eq_zero_iff] at * <;>
      split_ifs <;> omega
  · have hk := k.isLt
    by_cases e : j.val = k.val+1
    · refine ⟨_, (out_B _ _).mpr (Or.inr rfl),?_⟩
      simp [sees,cost,child,tail,Fin.ext_iff,e]
      omega
    refine ⟨_, (out_B _ _).mpr (Or.inl rfl),?_⟩
    simp [B,sees,cost] at *
    omega
  have hk := k.isLt
  refine ⟨_, (out_H hn _ _).mpr rfl,?_⟩
  unfold nextB
  split <;> simp [H,tip,right,sees,cost,tail,Fin.ext_iff] at * <;> split_ifs <;> omega

end Family

end NetworkNodalBoundsChallenge
