module
public import StackOrientation.Rank
@[expose] public noncomputable section
namespace StackOrientation
open Finset

def strip (t : ℕ) :=
  ((Icc 0 (4*t+2)) ×ˢ (Icc 0 (4*t+2))).filter fun a =>
    (a.1 = 0 ∧ (a.2 = 1 ∨ a.2 = 2)) ∨
    (0 < a.1 ∧ a.1 ≤ 4*t ∧
      (a.2 = a.1+2 ∨ (a.1%4 = 1 ∧ a.2 = a.1+3) ∨ (a.1%4 = 2 ∧ a.2 = a.1+1)))

variable {t : ℕ} (ht : 0 < t)

theorem strip_in (v : ℕ) (h : v ∈ Icc 1 (4*t+2)) :
    (parents (strip t) v).card = if v%4 = 0 ∨ v%4 = 3 then 2 else 1 := by
  simp only [mem_Icc] at h
  split
  next m =>
    rcases m with m|m
    · apply in_two (x:=v-3) (y:=v-2) (by omega)
      intro u; simp [strip]; omega
    apply in_two (x:=v-2) (y:=v-1) (by omega)
    intro u; simp [strip]; omega
  apply in_one (x:=v-2)
  intro u; simp [strip]; omega

theorem strip_out (v : ℕ) (h : 1 ≤ v) :
    outdeg (strip t) v = if 4*t < v then 0 else if v%4 = 1 ∨ v%4 = 2 then 2 else 1 := by
  split
  · apply out_none
    intro w; simp [strip]; omega
  split
  next m =>
    rcases m with m|m
    · apply out_two (x:=v+2) (y:=v+3) (by omega)
      intro w; simp [strip]; omega
    apply out_two (x:=v+2) (y:=v+1) (by omega)
    intro w; simp [strip]; omega
  apply out_one (x:=v+2)
  intro w; simp [strip]; omega

include ht

theorem strip_pattern : Pattern (4*t+2) (strip t) := by
  refine ⟨by omega,?_,?_,?_,?_,⟨4*t+2,by simp,?_⟩,?_⟩
  · rintro ⟨u,v⟩ h; simp [strip] at h ⊢; omega
  · intro v; simp [strip]; omega
  · simp [strip]
  · intro v hv
    rw [strip_in (t:=t) v hv,strip_out (t:=t) v (mem_Icc.mp hv).1]
    simp [mem_Icc] at hv
    split_ifs <;> omega
  · rw [strip_out (t:=t) _ (by omega),ite_eq_left (by omega)]
  rintro ⟨u,v⟩ h
  by_cases z : u = 0
  · subst u
    have : (parents (strip t) 0).card = 0 := in_none fun w => by simp [strip]
    simp [this]
  simp [strip] at h
  change (parents (strip t) u).card = 2 → (parents (strip t) v).card ≠ 2
  rw [strip_in (t:=t) u (by simp; omega),strip_in (t:=t) v (by simp; omega)]
  split_ifs <;> omega

theorem strip_leaf : (leaves (base (4*t+2) (strip t))).card = 2 := by
  have eq : leaves (base (4*t+2) (strip t)) = Icc (4*t+1) (4*t+2) := by
    ext v
    rw [(strip_pattern ht).leaf_iff]
    by_cases z : v = 0
    · simp [z]
    rw [strip_out (t:=t) v (by omega)]
    simp only [mem_Icc]
    split_ifs <;> simp <;> omega
  rw [eq,Nat.card_Icc]
  omega

omit ht in
theorem strip_layers (k : ℕ) (hk : k ≤ t) :
    ∑ v ∈ Icc 1 (4*k), (parents (strip t) v).card = 6*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 4*(k+1) = 4*k+1+1+1+1 by omega]
    iterate 4 rw [sum_Icc_succ_top (by omega)]
    rw [ih (by omega),strip_in (t:=t) _ (by simp; omega),strip_in (t:=t) _ (by simp; omega),
      strip_in (t:=t) _ (by simp; omega),strip_in (t:=t) _ (by simp; omega)]
    split_ifs <;> omega

theorem strip_rank :
    cycleRank (base (4*t+2) (strip t)) (Icc 1 (4*t)) = 2*t ∧
    cycleRank (base (4*t+2) (strip t)) (Icc 1 (4*t+2)) = 2*t := by
  have b := strip_pattern ht
  constructor
  · rw [b.rank_at _ (by omega),strip_layers (t:=t) t le_rfl]; omega
  rw [b.rank_at _ (by omega),sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),
    strip_layers (t:=t) t le_rfl,strip_in (t:=t) _ (by simp),strip_in (t:=t) _ (by simp)]
  split_ifs <;> omega

end StackOrientation
