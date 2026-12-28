module

public import MasnHardness.Board

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {q t : ℕ} {x y z : Point q t}
open Point

lemma adv_eq {i : Slot q} (h : i.val < q) : (advance i).val = i.val + 1 := by simp [advance,h]
lemma adv_ne {i : Slot q} (h : i.val < q) : advance i ≠ 0 := by
  intro e
  have g := adv_eq h
  rw [e] at g
  simp at g
lemma ret_adv {i : Slot q} (h : i.val < q) : retreat (advance i) = i := by
  ext
  simp [retreat,adv_eq h]

lemma last_eq {i : Slot q} (h : ¬ i.val < q) : i = Fin.last q := by
  ext
  simp only [Fin.val_last]
  omega

lemma ret_lt {i : Slot q} (h : i ≠ 0) : (retreat i).val < q := by
  simp only [retreat]
  have : i.val ≠ 0 := fun e => h (Fin.ext e)
  omega

lemma adv_ret {i : Slot q} (h : i ≠ 0) : advance (retreat i) = i := by
  ext
  rw [adv_eq (ret_lt h)]
  simp only [retreat]
  have : i.val ≠ 0 := fun e => h (Fin.ext e)
  omega

lemma from_output (h : y ∈ output x) : x ∈ sources y := by
  cases x with
  | spine i =>
    rw [output,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · simp [sources]
    · by_cases g : i.val < q
      · simp [Point.next,g,sources,adv_ne g,ret_adv g]
      · simp [Point.next,sources,last_eq g]
  | row i c j =>
    rw [output,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · simp [sources]
    · by_cases g : j.val < q
      · simp [via,g,sources,adv_ne g,ret_adv g]
      · simp [via,sources,last_eq g]
  | column c j i =>
    obtain rfl := mem_singleton.mp h
    by_cases g : i.val < q
    · simp [down,g,sources,adv_ne g,ret_adv g]
    · simp [down,sources,last_eq g]
  | trail i =>
    rw [output,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · simp [sources]
    · by_cases g : i.val < t
      · simp [Point.follow,g,sources,adv_ne g,ret_adv g]
      · simp [Point.follow,sources,last_eq g]
  | tip => contradiction
  | _ =>
    rw [output,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [sources,arise]

lemma to_output (h : x ∈ sources y) : y ∈ output x := by
  cases y with
  | spine i =>
    by_cases g : i = 0
    · simp [g,sources] at h
    simp only [sources,g,ite_false,mem_singleton] at h
    subst x
    simp [output,Point.next,ret_lt g,adv_ret g]
  | row i c j =>
    obtain rfl := mem_singleton.mp h
    change _ ∈ output (if j = 0 then arise c i else Point.row i c (retreat j))
    by_cases g : j = 0
    · subst j
      fin_cases c <;> simp [arise,output]
    · simp [g,output,Point.via,ret_lt g,adv_ret g]
  | column c j i =>
    rw [sources,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · simp [output]
    by_cases g : i = 0
    · simp [g,output,Point.via]
    · simp [g,output,Point.down,ret_lt g,adv_ret g]
  | hub c j =>
    obtain rfl := mem_singleton.mp h
    simp [output,Point.down]
  | trail i =>
    rw [sources,mem_singleton] at h
    subst x
    by_cases g : i = 0
    · simp [g,output,Point.next]
    · simp [g,output,Point.follow,ret_lt g,adv_ret g]
  | tip a =>
    cases a with
    | occurrence c j b =>
      rw [sources,mem_singleton] at h
      subst x
      fin_cases b <;> simp [output]
    | localPair i b =>
      rw [sources,mem_singleton] at h
      subst x
      cases b <;> simp [output]
    | guard | cap =>
      rw [sources,mem_singleton] at h
      subst x
      simp [output,Point.follow]
  | _ =>
    rw [sources,mem_singleton] at h
    subst x
    simp [output]

lemma rise (h : y ∈ output x) : height x < height y := by
  cases x with
  | spine i =>
    rw [output,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · simp [height];omega
    · by_cases g : i.val < q
      · simp [Point.next,g,height,adv_eq g]
      · simp [Point.next,g,height];omega
  | row i c j =>
    rw [output,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · simp only [height]; omega
    · by_cases g : j.val < q
      · simp [Point.via,g,height,adv_eq g]
      · simp [Point.via,g,height]; omega
  | column c j i =>
    rw [output,mem_singleton] at h
    subst y
    by_cases g : i.val < q
    · simp [Point.down,g,height,adv_eq g]
    · simp [Point.down,g,height]; omega
  | trail i =>
    rw [output,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · simp only [height]; omega
    · by_cases g : i.val < t
      · simp [Point.follow,g,height,adv_eq g]
      · simp [Point.follow,g,height]; omega
  | tip => contradiction
  | _ =>
    rw [output,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp only [height,Fin.val_zero] <;> omega

end
end MasnHardnessChallenge
