module

public import SplitTest.Precision
public import SplitTest.RefreshDefs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {A T : Type} [Fintype A] [Fintype T] {p : A → ℝ} {X : A → Table T} {n : ℕ}

omit [Fintype T] in
theorem dna_scale {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I]
    (four : Fintype.card G = 4) (S : I → T → Bool) :
    RangeScale (scores G S) (2/3) := by
  refine ⟨by norm_num,?_⟩
  intro x a b
  unfold scores agree
  split <;> norm_num [four]

theorem example_tail (enough : 600 ≤ n) : tail n (3/20) ≤ 1/640 := by
  have b : (600:ℝ) ≤ n := by exact_mod_cast enough
  have l : 640 ≤ Real.exp (6 * 1 + 3/4) := by
    rw [Real.exp_add,show (6:ℝ) = (↑(6:ℕ):ℝ) by norm_num,Real.exp_natCast_mul]
    have e : (27/10:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have p := mul_le_mul (pow_le_pow_left₀ (by norm_num) e 6) (Real.add_one_le_exp (3/4))
      (by norm_num) (by positivity)
    exact le_trans (by norm_num) p
  calc tail n (3/20)
    _ ≤ Real.exp (-(6*1+3/4)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1/640 := by rw [Real.exp_neg,inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) l

theorem quartet_example (enough : 600 ≤ n) (card : Fintype.card T = 4)
    (law : Law p) (b : RangeScale X (2/3)) (unit : UnitTable (meanTable p X)) :
    (Ties (meanTable p X) → chance (iid n p) (scan X (1/10)) ≤ 1/20) ∧
    (∀ i j k l, ExampleMeans (meanTable p X) i j k l →
      chance (iid n p) (fun x => ¬scan X (1/10) x) ≤ 1/50) := by
  have hn : 0 < n := by omega
  have eq : (1:ℝ)/10 = 2/3*(3/20) := by norm_num
  rw [eq]
  constructor
  · intro tie
    refine (scaled_level hn law b unit tie (by norm_num)).trans ?_
    rw [card]
    push_cast
    linarith [example_tail enough]
  rintro i j k l ⟨dist,m₁,m₂,m₃,m₄,m₅,m₆⟩
  refine (scaled_miss (u:=3/20) hn law b dist (by norm_num) ?_).trans ?_
  · norm_num [Separates,top,bottom,clip,m₁,m₂,m₃,m₄,m₅,m₆,max_def,min_def]
  · linarith [example_tail enough]

end SplitTest
