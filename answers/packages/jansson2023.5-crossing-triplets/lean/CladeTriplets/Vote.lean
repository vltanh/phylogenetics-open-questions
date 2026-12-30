module
public import CladeTriplets.Results
public import CladeTriplets.BatchDefs

@[expose] public noncomputable section

namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {I P Q A B U V : Clade n} {x y z : Fin n}

theorem ordered_third (w : Fin n → ℚ) (I : Clade n) :
    volume (score w (inside I I I)) = 6 * thirdWeight w I := by
  let a := atom w I
  let b := atom (fun x => w x ^ 2) I
  let c := atom (fun x => w x ^ 3) I
  have formula : score w (inside I I I) = fun x y z =>
      a x * a y * a z -
      (if x = y then b x * a z else 0) -
      (if x = z then b x * a y else 0) -
      (if y = z then a x * b y else 0) +
      (if x = y then if y = z then c x + c x else 0 else 0) := by
    funext x y z
    by_cases h : x = y
    · subst y
      by_cases k : x = z
      · subst z
        simp [score,Distinct,a,b,c,atom]
        split <;> ring
      simp [score,Distinct,k,a,b,atom]
      split_ifs <;> ring
    by_cases k : x = z
    · subst z
      simp [score,Distinct,h,Ne.symm h,a,b,atom]
      split_ifs <;> ring
    by_cases l : y = z
    · subst z
      simp [score,Distinct,h,a,b,atom]
      split_ifs <;> ring
    simp [score,Distinct,h,k,l,a,atom,inside]
    split_ifs <;> simp_all
  rw [formula]
  simp only [a,b,c,volume,sum_add_distrib,sum_sub_distrib,sum_ite_irrel,sum_const_zero,
    sum_ite_eq,mem_univ,ite_true,← mul_sum,← sum_mul,atoms,thirdWeight]
  ring

theorem volume_sub (f g : Score n) :
    volume (fun a b c => f a b c - g a b c) = volume f - volume g := by
  simp only [volume,sum_sub_distrib]

private theorem mass_diff (w : Fin n → ℚ) (s : A ⊆ I) :
    quantity w (I \ A) = quantity w I - quantity w A := by
  exact sum_sdiff_eq_sub s

theorem cyclic_mass (f : Score n) :
    volume (fun x y z => f x y z + f x z y + f y z x) = 3 * volume f := by
  have a : volume (fun x y z => f y z x) = volume f :=
    (perm12 (fun x y z => f x z y)).trans (perm23 f)
  rw [volume_add,volume_add,a,perm23]
  ring

theorem symmetric_mass (f : Score n) : volume (sym f) = 6 * volume f := by
  have a : volume (fun x y z => f y z x) = volume f :=
    (perm12 (fun x y z => f x z y)).trans (perm23 f)
  have b : volume (fun x y z => f z x y) = volume f :=
    (perm23 (fun x y z => f y x z)).trans (perm12 f)
  have c : volume (fun x y z => f z y x) = volume f :=
    (perm12 (fun x y z => f z x y)).trans b
  unfold sym
  simp only [volume_add,a,b,c,perm12]
  ring

theorem ordered_repeat (w : Fin n → ℚ) (I A : Clade n) (ha : A ⊆ I) :
    volume (score w (fun x y z => inside I I I x y z ∧ major A x y z)) =
      6 * repeatMass w I A := by
  let f := score w (inside A A (I \ A))
  have dis : Disjoint A (I \ A) := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  have eq : score w (fun x y z => inside I I I x y z ∧ major A x y z) =
      fun x y z => score w (inside A A A) x y z + (f x y z + f x z y + f y z x) := by
    funext x y z
    simp only [f,score,inside,major,mem_sdiff,Distinct]
    grind
  rw [eq,volume_add,cyclic_mass,ordered_third]
  unfold f
  rw [pair_box w dis,mass_diff w ha,repeatMass]
  ring

set_option maxHeartbeats 900000 in
theorem ordered_joint (w : Fin n → ℚ) (I A B : Clade n) (ha : A ⊆ I) (hb : B ⊆ I) :
    volume (score w (fun x y z => inside I I I x y z ∧ major A x y z ∧ major B x y z)) =
      6 * jointMass w I A B := by
  let f := score w (inside (A ∩ B) (A \ (A ∩ B)) (B \ (A ∩ B)))
  have eq : score w (fun x y z => inside I I I x y z ∧ major A x y z ∧ major B x y z) =
      fun x y z => score w (fun i j k => inside I I I i j k ∧ major (A ∩ B) i j k) x y z +
        sym f x y z := by
    funext x y z
    simp only [sym,f,score,inside,major,mem_sdiff,mem_inter,Distinct]
    grind
  have dis : Disjoint (A \ (A ∩ B)) (B \ (A ∩ B)) := by
    rw [disjoint_left]
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [eq,volume_add,symmetric_mass,ordered_repeat _ _ _ (inter_subset_left.trans ha)]
  unfold f
  rw [disjoint_box w (disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h)
      (disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h) dis,
    mass_diff _ inter_subset_left,mass_diff _ inter_subset_right,jointMass]
  ring

theorem ordered_equiv (w : Fin n → ℚ) (R : Rule n) :
    orderedMass w R = volume (score w R) := by
  unfold orderedMass volume
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  unfold score Distinct
  split <;> simp_all

theorem third_formula (w : Fin n → ℚ) (I : Clade n) :
    orderedMass w (fun x y z => x ∈ I ∧ y ∈ I ∧ z ∈ I) = 6 * thirdWeight w I := by
  rw [ordered_equiv]
  exact ordered_third w I

theorem repeat_formula (w : Fin n → ℚ) (I A : Clade n) (ha : A ⊆ I) :
    orderedMass w (fun x y z => (x ∈ I ∧ y ∈ I ∧ z ∈ I) ∧ major A x y z) =
      6 * repeatMass w I A := by
  rw [ordered_equiv]
  exact ordered_repeat w I A ha

theorem joint_formula (w : Fin n → ℚ) (I A B : Clade n) (ha : A ⊆ I) (hb : B ⊆ I) :
    orderedMass w (fun x y z => (x ∈ I ∧ y ∈ I ∧ z ∈ I) ∧ major A x y z ∧ major B x y z) =
      6 * jointMass w I A B := by
  rw [ordered_equiv]
  exact ordered_joint w I A B ha hb

end CladeTriplets
