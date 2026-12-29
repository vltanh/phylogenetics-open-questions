module
public import CladeTriplets.Batch
public import CladeTriplets.BatchDefs

@[expose] public noncomputable section

namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {I P Q A B U V : Clade n} {x y z : Fin n}

theorem cell_formula (T S : Tree n) (w : Fin n → ℚ) (P Q : Clade n) :
    orderedMass w (fun x y z => fanAt T P x y z ∧ fanAt S Q x y z) =
      6 * fanCell T S w P Q := by
  rw [ordered_equiv]
  exact fan_volume T S w P Q

theorem slot_total (T : Tree n) : sizeSum T = (inner T).card + (edges T).card := by
  have total := internal_partition T (fun _ => (1 : ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at total
  simp only [sizeSum,slots,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,total]

private def jointParents (T S : Tree n) :=
  univ.image fun x : Fin n => (parent T {x},parent S {x})

private theorem unit_bound (T S : Tree n) (P Q : Clade n) :
    (if needed T S P Q then slots T P * slots S Q else 0) ≤
      extra T P * slots S Q + slots T P * extra S Q +
        (if (P,Q) ∈ jointParents T S then 4 else 0) := by
  split
  next h =>
    by_cases a : 1 < (internal T P).card
    · have he : extra T P = slots T P := ite_eq_left a
      rw [he]
      omega
    by_cases b : 1 < (internal S Q).card
    · have he : extra S Q = slots S Q := ite_eq_left b
      rw [he]
      omega
    obtain ⟨x,e,f⟩ := (h.resolve_left a).resolve_left b
    have hit : (P,Q) ∈ jointParents T S :=
      mem_image.mpr ⟨x,mem_univ _,Prod.ext e f⟩
    rw [ite_eq_left hit]
    have ub : slots T P * slots S Q ≤ 2*2 :=
      Nat.mul_le_mul (by unfold slots; omega) (by unfold slots;omega)
    omega
  exact Nat.zero_le _

theorem batch_work (T S : Tree n) :
    batchWork T S ≤ branchSum T * sizeSum S + sizeSum T * branchSum S + 4*n := by
  let J := jointParents T S
  have pairs : (∑ P ∈ inner T, ∑ Q ∈ inner S, if (P,Q) ∈ J then 4 else 0) ≤ 4*n := by
    rw [← sum_product (f := fun p => if p ∈ J then 4 else (0 : ℕ))]
    simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
    have h : ((inner T ×ˢ inner S).filter (· ∈ J)).card ≤ n := by
      have sub : (inner T ×ˢ inner S).filter (· ∈ J) ⊆ J :=
        fun _ a => (mem_filter.mp a).2
      exact (card_le_card sub).trans (card_image_le.trans (by simp))
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left 4 h
  unfold batchWork
  apply le_trans (sum_le_sum (fun P _ => sum_le_sum (fun Q _ => unit_bound T S P Q)))
  simp only [sum_add_distrib,← mul_sum,← sum_mul]
  exact Nat.add_le_add_left pairs _

theorem rank_prefix (r : Fin n → ℕ) (h : Monotone r) (i : Fin n) (t : ℕ) :
    r i < t ↔ i.val < threshold r t := by
  unfold threshold
  constructor
  · intro hi
    have sub : Iic i ⊆ univ.filter (fun j => r j < t) :=
      fun j hj => mem_filter.mpr ⟨mem_univ _,(h (mem_Iic.mp hj)).trans_lt hi⟩
    simpa using card_le_card sub
  intro hi
  by_contra! hn
  have sub : univ.filter (fun j => r j < t) ⊆ Iio i := by
    intro j hj
    apply mem_Iio.mpr
    by_contra! he
    exact (mem_filter.mp hj).2.not_ge (hn.trans (h he))
  have bound := card_le_card sub
  simp at bound
  omega

theorem rectangle_prefix (w : Fin n → ℚ) (r s : Fin n → ℕ)
    (hr : Monotone r) (hs : Monotone s) (a b c d : ℕ) :
    let l := max (threshold r a) (threshold s c)
    let u := min (threshold r b) (threshold s d)
    (∑ i, if a ≤ r i ∧ r i < b ∧ c ≤ s i ∧ s i < d then w i else 0) =
      initial w (max l u) - initial w l := by
  dsimp only [initial]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have e := rank_prefix r hr i a
  have f := rank_prefix r hr i b
  have g := rank_prefix s hs i c
  have k := rank_prefix s hs i d
  split_ifs <;> first | ring1 | omega

theorem unique_fan_cell (T : Tree n) (P : Clade n) (p : P ∈ inner T)
    (x y z : Fin n) (d : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    fanAt T P x y z ↔ shape T x y z = 0 ∧ cover T {x,y,z} = P :=
  fan_location T P p x y z d

end CladeTriplets
