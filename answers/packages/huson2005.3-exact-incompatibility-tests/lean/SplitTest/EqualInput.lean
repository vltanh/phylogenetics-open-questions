module

public import SplitTest.RefreshDefs
public import SplitTest.Resample

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {G : Type} [Fintype G] [AddCommGroup G] {r : ℝ}

theorem weight_law (h : r ∈ Set.Icc 0 1) : Law (weight r : G → ℝ) := by
  have pos : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine ⟨fun z => add_nonneg ?_ (div_nonneg (sub_nonneg.mpr h.2) pos.le),?_⟩
  · split
    · exact h.1
    · exact le_rfl
  simp [weight,sum_add_distrib,nsmul_eq_mul]
  field_simp
  ring

omit [AddCommGroup G] in
theorem agree_symm (a b : G) : agree a b = agree b a := by simp [agree,eq_comm]

theorem agree_translate (x a b : G) : agree (x+a) (x+b) = agree a b := by
  simp [agree]

variable [Nontrivial G]

omit [AddCommGroup G] in
theorem agree_bound (a b : G) : agree a b ∈ Set.Icc (-1) 1 := by
  have two : (2:ℝ) ≤ Fintype.card G := by
    exact_mod_cast (show 2 ≤ Fintype.card G from Fintype.one_lt_card)
  have l : 0 < (Fintype.card G : ℝ) - 1 := by linarith
  have u := (div_le_iff₀ l).mpr (show 1 ≤ 1 * ((Fintype.card G : ℝ) - 1) by linarith)
  have n := div_nonneg (show (0:ℝ) ≤ 1 by norm_num) l.le
  unfold agree
  split <;> constructor <;> linarith

theorem centered (a b : G) : ∑ y : G, agree (y + a) b = 0 := by
  have pos : (1:ℝ) < Fintype.card G := by exact_mod_cast Fintype.one_lt_card
  let c := 1 / ((Fintype.card G : ℝ) - 1)
  have val (y : G) : agree (y+a) b = (if y = b-a then 1+c else 0) - c := by
    unfold agree
    rw [← eq_sub_iff_add_eq]
    split <;> simp [c]
  simp only [val,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
  dsimp only [c]
  field_simp
  ring

theorem transition (r : ℝ) (a b : G) :
    avg (weight r) (fun y => agree (y+a) b) = r * agree a b := by
  simp only [avg,weight,add_mul,ite_mul,zero_mul,sum_add_distrib,← mul_sum,centered,
    sum_ite_eq',mem_univ,ite_true,zero_add,mul_zero,add_zero]

theorem absorb (hr : r ∈ Set.Icc 0 1) (s t : Bool) (a b : G) :
    avg (weight r) (fun y => agree ((if s then y else 0)+a) ((if t then y else 0)+b)) =
    (if s = t then 1 else r) * agree a b := by
  cases s <;> cases t <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    zero_add,agree_translate,one_mul]
  · exact (weight_law (G:=G) hr).const _
  · simp_rw [agree_symm _ (_ + b)]
    rw [transition,agree_symm]
  · exact transition _ _ _
  · exact (weight_law (G:=G) hr).const _

variable {T I : Type} [Fintype I] {q : I → ℝ}

omit [Nontrivial G] in
theorem mutation_law [DecidableEq I] (h : Regular q) : Law (mutations G q) :=
  Law.product (q:=fun i => weight (q i)) (fun i => weight_law (h i))

omit [Nontrivial G] [Fintype I] [Fintype G] in
theorem spread_insert [DecidableEq I] (S : I → T → Bool) (J : Finset I)
    (i : I) (hi : i ∉ J) (x : I → G) (y : G) (a : T) :
    spread S (insert i J) (Function.update x i y) a =
      (if S i a then y else 0) + spread S J x a := by
  unfold spread
  rw [sum_insert hi,Function.update_self]
  congr 1
  exact sum_congr rfl (fun j h => by rw [Function.update_of_ne (ne_of_mem_of_not_mem h hi)])

theorem scores_bounded (S : I → T → Bool) : Bounded (scores G S) :=
  fun _ _ _ => agree_bound _ _

theorem score_mean [DecidableEq I] (G : Type) [Fintype G] [AddCommGroup G] [Nontrivial G]
    (h : Regular q) (S : I → T → Bool) :
    meanTable (mutations G q) (scores G S) = signal S q := by
  funext a b
  unfold meanTable scores signal
  induction (univ : Finset I) using Finset.induction_on with
  | empty =>
    simp only [spread,sum_empty,prod_empty,agree,↓reduceIte]
    exact (mutation_law h).const 1
  | @insert i J hi ih =>
    unfold mutations at *
    rw [resample i (p:=fun j => weight (q j)) (weight_law (h i))]
    simp only [spread_insert S J i hi,absorb (h i)]
    rw [avg_mul,ih,prod_insert hi]
    rfl

end SplitTest
