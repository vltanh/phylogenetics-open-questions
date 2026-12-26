module
public import BranchDLT.Bellman
import Mathlib.Tactic
@[expose] public noncomputable section
namespace BranchDLT
open Finset
open scoped Classical

variable {I P : Type*}

theorem vertical (D L d k r m : ℤ) :
    ordinary D L d k r m = (D+d*L)*m - D + D*r - L*(k-r) := by
  unfold ordinary
  ring

theorem horizontal (D L T r m v h : ℤ) :
    donor D L T r m v h = (D+L)*m - D + D*r - L*v + T*h := by
  unfold donor
  ring

theorem binary (D L T : ℤ) :
    ordinary D L 2 2 2 0 = D ∧ ordinary D L 2 2 1 1 = D+L ∧
    ordinary D L 2 2 0 1 = 0 ∧ donor D L T 2 0 0 0 = D ∧
    donor D L T 1 1 1 0 = D ∧ donor D L T 1 1 0 1 = D+L+T ∧
    donor D L T 0 1 1 1 = T ∧ donor D 0 T 1 1 0 1 = D+T := by
  simp only [ordinary, donor]
  repeat' apply And.intro
  all_goals ring

theorem splitPrice (D L d r k m : ℤ) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hk : 2 ≤ k) (cover : k-r ≤ d*m) (pos : 0 ≤ D) (loss : 0 ≤ L) :
    0 ≤ ordinary D L d k r m := by
  have h : 1 ≤ r+m := by
    by_contra! e
    have z : m = 0 := by omega
    rw [z,mul_zero] at cover
    omega
  exact add_nonneg (mul_nonneg pos (by omega)) (mul_nonneg loss (by omega))

variable [Fintype I]

theorem tighten (w : I → P → ℤ) (a b : ℤ) (ha : 0 ≤ a)
    (stay : P) (m : ℤ) (hm : 0 ≤ m) (f : I → P) (cap : capacity stay m f) :
    ∃ l : ℤ, 0 ≤ l ∧ l ≤ m ∧ capacity stay l f ∧
      (l = 0 ∨ ∃ p, p ≠ stay ∧ load f p = l) ∧ total w a b l f ≤ total w a b m f := by
  let C (x : ℕ) := capacity stay x f
  have ex : ∃ x, C x := ⟨m.toNat,by simpa [C,Int.toNat_of_nonneg hm] using cap⟩
  let l := Nat.find ex
  have h : capacity stay l f := Nat.find_spec ex
  have le : l ≤ m.toNat := Nat.find_min' ex (by simpa [C,Int.toNat_of_nonneg hm] using cap)
  refine ⟨l,by omega,by omega,h,?_,?_⟩
  · by_contra! r
    have u : C (l-1) := by
      intro p hp
      have e := h p hp
      have ne := r.2 p hp
      omega
    have g : l ≤ l-1 := Nat.find_min' ex u
    omega
  · exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (show (l:ℤ) ≤ m by omega) ha)
      le_rfl) le_rfl

theorem searchValue (ok : I → P → Prop) (w : I → P → ℤ) (a b : ℤ) (stay : P)
    (k m v : ℤ) (M : optimum ok w a b stay m v) (lo : 0 ≤ m) (hi : m < k)
    (minimal : ∀ l, 0 ≤ l → l < k → ∀ y, optimum ok w a b stay l y → v ≤ y)
    (existsMin : ∀ l f, works ok stay l f → ∃ y, optimum ok w a b stay l y) :
    best {z | ∃ l f, 0 ≤ l ∧ l < k ∧ works ok stay l f ∧ total w a b l f = z} v := by
  obtain ⟨f,h,e⟩ := M.1
  refine ⟨⟨m,f,lo,hi,h,e⟩,?_⟩
  rintro z ⟨l,g,p,q,u,rfl⟩
  obtain ⟨y,bestY⟩ := existsMin l g u
  exact (minimal l p q y bestY).trans (bestY.2 g u)

end BranchDLT
