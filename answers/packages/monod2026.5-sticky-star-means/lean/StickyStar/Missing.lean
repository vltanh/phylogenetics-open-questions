module

public import StickyStar.Product

@[expose] public section
namespace StickyStar
open Finset
noncomputable section
variable {C I : Type*} [Fintype C] [Nonempty C] [DecidableEq C] [Fintype I] [DecidableEq I]

private def avoid (c x : C) : ℝ := if x = c then 0 else 1

private def miss (c : C) (σ : I → C) := ∏ i, avoid c (σ i)

private theorem singleton (c : C) :
    average (miss (I := I) c) =
      (1-1/(Fintype.card C : ℝ)) ^ Fintype.card I := by
  have h : 0 < (Fintype.card C : ℝ) := by positivity
  have eq : average (avoid c) = 1-1/(Fintype.card C : ℝ) := by
    have e : avoid c = fun x => 1 - if x = c then 1 else 0 := by
      funext x
      unfold avoid
      split <;> norm_num
    rw [e]
    simp [average, sum_sub_distrib]
    field_simp
  unfold miss
  rw [average_prod (fun _ : I => avoid c)]
  simp [eq]

private theorem joint (c d : C) :
    average (fun σ : I → C => miss c σ * miss d σ) ≤
      (if c=d then (1-1/(Fintype.card C : ℝ)) ^ Fintype.card I else 0) +
        ((1-1/(Fintype.card C : ℝ)) ^ Fintype.card I)^2 := by
  by_cases e : c=d
  · subst d
    have id : (fun σ : I → C => miss c σ * miss c σ) = miss c := by
      funext σ
      unfold miss
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      unfold avoid
      split <;> norm_num
    rw [id,singleton,ite_eq_left rfl]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h : 0 < (Fintype.card C : ℝ) := by positivity
  have eq : average (fun x => avoid c x * avoid d x) ≤ (1-1/(Fintype.card C : ℝ))^2 := by
    have identity (x : C) : avoid c x * avoid d x =
        1 - (if x=c then (1:ℝ) else 0) - (if x=d then 1 else 0) := by
      unfold avoid
      split_ifs <;> grind
    simp only [average,identity,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
      sum_ite_eq',mem_univ,ite_eq_left]
    field_simp
    nlinarith
  have lo : 0 ≤ average (fun x => avoid c x * avoid d x) :=
    div_nonneg (sum_nonneg fun x _ => mul_nonneg (by unfold avoid; split <;> norm_num)
      (by unfold avoid; split <;> norm_num)) h.le
  simp only [miss,← prod_mul_distrib,ite_eq_right e,zero_add]
  rw [average_prod (fun _ : I => fun x => avoid c x * avoid d x),prod_const,card_univ,
    ← pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ lo eq _

theorem vacancy (bad : (I → C) → Prop)
    (failure : ∀ σ, ¬ Function.Surjective σ → bad σ) :
    let L := (Fintype.card C : ℝ) * (1-1/(Fintype.card C : ℝ)) ^ Fintype.card I
    L / (1 + L) ≤ risk bad := by
  classical
  let m : ℝ := Fintype.card C
  let p := (1-1/m) ^ Fintype.card I
  let N := fun σ : I → C => ∑ c, miss c σ
  let L := m*p
  let T := 1+L
  let b := fun σ => if bad σ then (1:ℝ) else 0
  have hm : 1 ≤ m := by unfold m; exact_mod_cast Fintype.card_pos (α := C)
  have hm' : 0 < m := by linarith
  have hp : 0 ≤ p := pow_nonneg (sub_nonneg.mpr ((div_le_one hm').mpr hm)) _
  have ht : 0 < T := by unfold T L; positivity
  have mean : average N = L := by
    unfold average N
    rw [sum_comm,sum_div]
    change (∑ c, average (miss (I := I) c)) = L
    simp [singleton,L,p,m]
  have var : average (fun σ => N σ ^ 2) ≤ L + L^2 := by
    have row (c : C) : ∑ d, average (fun σ : I → C => miss c σ * miss d σ) ≤ p+m*p^2 := by
      refine (sum_le_sum fun d _ => joint (I := I) c d).trans ?_
      simp [sum_add_distrib,p,m]
    have bound := sum_le_sum (s := univ) (fun c _ => row c)
    have eq : average (fun σ => N σ ^ 2) =
        ∑ c, ∑ d, average (fun σ : I → C => miss c σ * miss d σ) := by
      simp only [average,N,sq,sum_mul_sum,← sum_div]
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro c _
      rw [sum_comm]
    rw [eq]
    refine bound.trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    unfold L m
    apply le_of_eq
    ring
  have cs : 2*T*average N ≤ T^2 * average b + average (fun σ => N σ ^ 2) := by
    simp only [average,← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro σ _
    unfold b
    split
    · nlinarith [sq_nonneg (T-N σ)]
    · next h =>
        have sur := not_not.mp (mt (failure σ) h)
        have zero : N σ = 0 := by
          apply sum_eq_zero
          intro c _
          obtain ⟨i,e⟩ := sur c
          exact prod_eq_zero (mem_univ i) (by simp [avoid,e])
        simp [zero]
  rw [mean] at cs
  change L / T ≤ average b
  apply (div_le_iff₀ ht).mpr
  apply le_of_mul_le_mul_left _ ht
  have e : T*L = L + L^2 := by unfold T; ring
  nlinarith only [cs,var,e]

end
end StickyStar
