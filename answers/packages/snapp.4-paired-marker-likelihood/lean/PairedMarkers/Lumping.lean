module

public import PairedMarkers.BlockDefs

public section
namespace PairedMarkers.Proof
open Finset

variable {K S : Type} [Fintype K] [DecidableEq K]

theorem type_sum (l : List K) (f : K → ℝ) :
    ∑ i : Fin l.length, f (l.get i) = ∑ a, (hist l a : ℝ) * f a := by
  induction l with
  | nil => simp [hist]
  | cons b l ih =>
    have h (a : K) : (hist (b::l) a : ℝ) = (if a=b then 1 else 0) + (hist l a : ℝ) := by
      by_cases eq : a=b
      · subst b
        simp [hist,add_comm]
      simp [hist,Ne.symm eq,eq]
    simp only [List.length_cons,Fin.sum_univ_succ,List.get_cons_zero]
    simp_rw [h,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib]
    simpa using ih

private theorem triangle {n : ℕ} (g : Fin n → Fin n → ℝ) (hs : ∀ i j, g i j = g j i) :
    2 * (∑ i, ∑ j, if i.val < j.val then g i j else 0) =
      (∑ i, ∑ j, g i j) - ∑ i, g i i := by
  have eq : (∑ i, ∑ j, if i.val < j.val then g i j else 0) =
      ∑ i, ∑ j, if j.val < i.val then g i j else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs j i]
  rw [two_mul,eq_sub_iff_add_eq]
  nth_rw 2 [eq]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have d : g i i = ∑ j, if i=j then g i j else 0 := by simp
  rw [d,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i.val j.val with a|a|a
  · simp [a,ne_of_lt (show i < j from a),not_lt_of_gt a]
  · simp [Fin.ext a]
  · simp [a,ne_of_gt (show i > j from a),not_lt_of_gt a]

theorem pair_sum (l : List K) (g : K → K → ℝ) (hs : ∀ a b, g a b = g b a) :
    (∑ i : Fin l.length, ∑ j : Fin l.length, if i.val < j.val then g (l.get i) (l.get j) else 0) =
      ∑ a, ∑ b, multiplicity (hist l) a b * g a b := by
  let x := hist l
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [triangle _ (fun i j => hs _ _)]
  rw [type_sum l (fun a => ∑ j : Fin l.length, g a (l.get j)), type_sum l (fun a => g a a)]
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro a _
  have d : (x a : ℝ) * g a a = ∑ b, if a=b then (x a : ℝ)*g a b else 0 := by simp
  rw [type_sum l (g a),mul_sum,d,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro b _
  unfold multiplicity
  by_cases eq : a=b
  · subst b
    simp only [ite_true,Nat.cast_choose_two,x]
    ring
  simp only [eq,ite_false,sub_zero]
  ring

omit [Fintype K] in
theorem collision_symm (M : Model S K) (hM : M.Valid) (x : K → ℕ)
    (y : Option (K → ℕ)) (a b : K) :
    collision M x y a b = collision M x y b a := by
  classical
  have h : hist [a,b] = hist [b,a] := by
    funext i
    by_cases ha : a=i <;> by_cases hb : b=i <;> simp [hist,ha,hb]
  unfold collision
  rw [hM.2.2.1 a b,hM.2.2.2.2.1 a b]
  cases (M.combine b a) <;> cases y <;> simp only
  split_ifs <;> first | rfl | simp only [update,h] at *; contradiction

theorem count_identity (M : Model S K) (hM : M.Valid) (l : List K) (y : Option (K → ℕ)) :
    (∑ i : Fin l.length, M.move (hist l) y (l.get i)) +
    (∑ i : Fin l.length, ∑ j : Fin l.length, if i.val < j.val then
      collision M (hist l) y (l.get i) (l.get j) else 0) = intensity M (hist l) y := by
  unfold intensity
  rw [type_sum l (M.move _ _),pair_sum l (collision M _ _) (collision_symm M hM _ _)]

theorem paired_valid (R : Rates) (hR : R.Valid) : (paired R).Valid := by
  refine ⟨hR.1,?_,?_,?_,fun _ _ => rfl,fun _ _ => ⟨zero_lt_one,le_rfl⟩⟩
  · intro x y a
    change 0 ≤ singleRate R x y a
    unfold singleRate
    cases y
    · exact le_rfl
    simp only
    apply add_nonneg
    · apply sum_nonneg
      intro s _
      cases (flip a s) <;> simp
      split <;> simp [hR.2.2]
    · cases (split a) with
      | none => exact le_rfl
      | some bc =>
        obtain ⟨b,c⟩ := bc
        simp only
        split <;> simp [hR.2.1]
  · change ∀ a b : Kind, union a b = union b a
    decide +kernel
  · change ∀ a b d : Kind, union a b = some d → ∀ s : Site,
      (allele d s).isSome = ((allele a s).isSome || (allele b s).isSome)
    decide +kernel

theorem paired_collision (R : Rates) (x : RawCounts) (y : Option RawCounts) (a b : Kind) :
    collision (paired R) x y a b = pairRate R x y a b := by
  unfold collision pairRate
  simp only [paired]
  cases (union a b) <;> cases y <;> simp only [sub_self,mul_zero,mul_one]
  rfl

theorem paired_intensity (R : Rates) (x : RawCounts) (y : Option RawCounts) :
    intensity (paired R) x y = countRate R x y := by
  simp only [intensity,paired_collision]
  rfl

theorem count_generator_agrees (R : Rates) (hR : R.Valid)
    (l : List Kind) (target : Option RawCounts) :
    labelledRate R l target = countRate R (listCount l) target := by
  have h := count_identity (paired R) (paired_valid R hR) l target
  simp only [paired_intensity,paired_collision] at h
  exact h

end PairedMarkers.Proof
