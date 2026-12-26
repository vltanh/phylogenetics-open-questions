module
public import SpineSize
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
namespace UniversalHeight.AllN
open Finset

/-- Number of leaves gained when the target size increases to m, for m ≥ 2. -/
def increment (m : ℕ) := 2^(Nat.log 2 m-1)

private def representative (m k : ℕ) := 2^k + m % 2^k

private theorem band (m k : ℕ) : Nat.log 2 (representative m k)=k := by
  have p := Nat.two_pow_pos k
  have r := Nat.mod_lt m p
  apply (Nat.log_eq_iff (Or.inr ⟨by decide,by unfold representative;omega⟩)).mpr
  unfold representative
  rw [pow_succ]; omega

private theorem divisible_diff {b m j : ℕ} (hj : j ≤ m) : b ∣ m-j ↔ j % b = m % b := by
  have sub := Nat.sub_add_cancel hj
  constructor
  · rintro ⟨q, hq⟩
    rw [←sub, hq, Nat.add_mod]; simp
  · intro same
    apply Nat.dvd_of_mod_eq_zero
    exact Nat.sub_mod_eq_zero_of_mod_eq same.symm

private theorem geom_shift (h : ℕ) (pos : 0 < h) :
    1 + ∑ k ∈ Ico 1 h, 2^(k-1) = 2^(h-1) := by
  induction h with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero => simp
    | succ h =>
      rw [sum_Ico_succ_top (by omega),←Nat.add_assoc,ih (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [pow_succ]; omega

/-- In each complete dyadic band exactly one earlier size contributes to the new slot. -/
theorem band_sum (m : ℕ) (hm : 2 ≤ m) :
    1 + ∑ j ∈ Ico 2 m, (if 2^(Nat.log 2 j) ∣ m-j then increment j else 0) = increment m := by
  let h := Nat.log 2 m
  have hpos : 1 ≤ h := Nat.le_log_of_pow_le (by decide) (by simpa)
  have low := Nat.pow_log_le_self 2 (by omega : m≠0)
  have high := Nat.lt_pow_succ_log_self (b:=2) (by decide) m
  let hits := (Ico 2 m).filter (fun j => 2^(Nat.log 2 j) ∣ m-j)
  have collect : ∑ j ∈ Ico 2 m, (if 2^(Nat.log 2 j) ∣ m-j then increment j else 0) =
      ∑ j ∈ hits, increment j := by rw [sum_filter]
  have valid {k : ℕ} (hk : k ∈ Ico 1 h) : representative m k ∈ hits := by
    obtain ⟨one,top⟩ := mem_Ico.mp hk
    have bnd := Nat.pow_le_pow_right (n:=2) (by decide) (show k+1 ≤ h by omega)
    have larger := Nat.pow_le_pow_right (n:=2) (by decide) one
    have r := Nat.mod_lt m (Nat.two_pow_pos k)
    have lt : representative m k < m := by
      dsimp [representative]; rw [pow_succ] at bnd; change 2^h≤m at low; omega
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp [representative];omega,lt⟩,?_⟩
    rw [band,divisible_diff lt.le]
    simp [representative]
  have onto {j : ℕ} (hj : j ∈ hits) :
      ∃ k∈Ico 1 h, representative m k=j := by
    obtain ⟨mem,dvd⟩ := mem_filter.mp hj
    obtain ⟨two,lt⟩ := mem_Ico.mp mem
    let k := Nat.log 2 j
    have one : 1≤k := Nat.le_log_of_pow_le (by decide) (by simpa)
    have lo := Nat.pow_log_le_self 2 (by omega : j≠0)
    have hi := Nat.lt_pow_succ_log_self (b:=2) (by decide) j
    change 2^k≤j at lo
    change j<2^(k+1) at hi
    rw [pow_succ] at hi
    have residue := (divisible_diff lt.le).mp dvd
    change j % 2^k = m % 2^k at residue
    have form : representative m k=j := by
      unfold representative; rw [←residue, Nat.mod_eq_sub_mod lo, Nat.mod_eq_of_lt (by omega)]
      omega
    have top : k < h := by
      by_contra! ge
      have power := Nat.pow_le_pow_right (n:=2) (by decide) ge
      have cap : m < 2^k+2^k := by change m<2^(h+1) at high; rw [pow_succ] at high; omega
      have le : 2^k ≤ m := by omega
      unfold representative at form
      rw [Nat.mod_eq_sub_mod le,Nat.mod_eq_of_lt (by omega)] at form
      omega
    exact ⟨k,mem_Ico.mpr ⟨one,top⟩,form⟩
  have image_eq : (Ico 1 h).image (representative m)=hits := by
    ext j
    exact ⟨fun m' => by obtain ⟨k,hk,rfl⟩ := mem_image.mp m'; exact valid hk,
      fun m' => mem_image.mpr (onto m')⟩
  rw [collect,←image_eq,sum_image (by
    intro i _ j _ eq
    simpa only [band] using congrArg (Nat.log 2) eq)]
  simp only [increment,band]
  exact geom_shift h hpos

end UniversalHeight.AllN
