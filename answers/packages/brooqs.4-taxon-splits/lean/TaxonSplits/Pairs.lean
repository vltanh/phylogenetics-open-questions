module

public import TaxonSplits.Defs

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

def other (i j : Fin n) := (univ.erase i).erase j

def pairs (a : Finset (Fin n)) (f : Fin n → Fin n → ℝ) :=
  ∑ x ∈ a, ∑ y ∈ a, if x < y then f x y else 0

lemma pair_twice (a : Finset (Fin n)) (f : Fin n → Fin n → ℝ) (hf : ∀ x y, f x y = f y x) :
    2 * pairs a f = ∑ x ∈ a, ∑ y ∈ a, if x ≠ y then f x y else 0 := by
  rw [two_mul,pairs]
  conv => lhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rcases lt_trichotomy x y with h|h|h
  · simp [h,not_lt.mpr h.le,h.ne]
  · simp [h]
  simp [h,not_lt.mpr h.le,h.ne',hf y x]

lemma pair_const (a : Finset (Fin n)) (r : ℝ) :
    pairs a (fun _ _ => r) = (a.card.choose 2 : ℝ) * r := by
  have he := pair_twice a (fun _ _ => r) (fun _ _ => rfl)
  have hh (x) (hx : x ∈ a) :
      (∑ y ∈ a, if x ≠ y then r else 0) = (a.card - 1 : ℝ) * r := by
    have ha := card_pos.mpr ⟨x,hx⟩
    rw [← sum_filter,show a.filter (fun y => x ≠ y) = a.erase x by ext; simp [ne_comm,and_comm]]
    rw [sum_const,card_erase_of_mem hx,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul] at he
  rw [Nat.cast_choose_two]
  linarith

lemma pair_same (a b : Finset (Fin n)) (r : ℝ) :
    pairs a (fun x y => if x ∈ b ∧ y ∈ b then r else 0) =
      ((a ∩ b).card.choose 2 : ℝ) * r := by
  rw [← pair_const,← filter_mem_eq_inter,pairs,pairs,sum_filter]
  apply sum_congr rfl
  intro x _
  rw [sum_filter]
  split_ifs with h
  · apply sum_congr rfl
    intro y _
    by_cases hy : y ∈ b <;> simp [h,hy]
  simp [h]

lemma pair_cross (a b : Finset (Fin n)) (r : ℝ) :
    pairs a (fun x y => if ¬(x ∈ b ↔ y ∈ b) then r else 0) =
      ((a ∩ b).card : ℝ) * (a \ b).card * r := by
  let f := fun x y => if ¬(x ∈ b ↔ y ∈ b) then r else (0 : ℝ)
  have hs (x y : Fin n) : f x y = f y x := by simp only [f,iff_comm]
  have he := pair_twice a f hs
  have hh (x) (_hx : x ∈ a) :
      (∑ y ∈ a, if x ≠ y then f x y else 0) =
      (if x ∈ b then ((a \ b).card : ℝ) * r else 0) +
        (if x ∉ b then ((a ∩ b).card : ℝ) * r else 0) := by
    by_cases h : x ∈ b
    · simp only [h,not_true,↓reduceIte,add_zero]
      rw [← nsmul_eq_mul,← sum_const,show a \ b = a.filter (· ∉ b) by ext; simp,sum_filter]
      apply sum_congr rfl
      intro y _
      by_cases hxy : x = y <;> subst_vars <;> simp_all [f]
    simp only [h,not_false_eq_true,↓reduceIte,zero_add]
    rw [← nsmul_eq_mul,← sum_const,← filter_mem_eq_inter,sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases hxy : x = y <;> subst_vars <;> simp_all [f]
  rw [sum_congr rfl hh,sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,
    show a.filter (· ∉ b) = a \ b by ext; simp,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at he
  change pairs a f = _
  linarith

end TaxonSplitsProof
