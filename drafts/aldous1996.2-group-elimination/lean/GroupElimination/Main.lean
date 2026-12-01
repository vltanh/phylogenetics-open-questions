module
public import GroupElimination.Rigidity
public import GroupElimination.Eliminate
public import GroupElimination.Examples
public import GroupElimination.Normalization
import Mathlib.Tactic

public noncomputable section
namespace GroupElimination

theorem eq_of_table {U V : Weights} (h : U.q = V.q) : U = V := by
  cases U; cases V
  congr 1

theorem comb_table : comb.q = combTable := by
  funext i j
  cases i <;> cases j <;> rfl

theorem model_examples :
    (∃ W : Weights, W.q = combTable ∧ Elimination W ∧ split W 2 2 = 0) ∧
    (∃ W : Weights, W.q = pdaTable ∧ Elimination W ∧ split W 2 2 = 1/15) ∧
    (∃ W : Weights, W.q = yuleTable ∧ Elimination W ∧ split W 2 2 = 1/9) :=
  ⟨⟨comb, comb_table, comb_elimination, example_quartets.1⟩,
   ⟨pda, rfl, pda_elimination, example_quartets.2.1⟩,
   ⟨yule, rfl, yule_elimination, example_quartets.2.2⟩⟩

theorem classification (W : Weights) :
    Elimination W ↔ W.q = combTable ∨ W.q = pdaTable ∨ W.q = yuleTable := by
  constructor
  · intro h
    have pick (V : Weights) (hv : Elimination V) (same : W.q 1 1 = V.q 1 1) : W = V :=
      determined_by_four W V h hv (by simp only [quartet_probability, same])
    rcases moment_trichotomy W h with hc | hy | hp
    · rw [pick comb comb_elimination (hc.trans example_moments.1.symm)]
      exact Or.inl comb_table
    · rw [pick yule yule_elimination (hy.trans example_moments.2.2.symm)]
      exact Or.inr (Or.inr rfl)
    · rw [pick pda pda_elimination (hp.trans example_moments.2.1.symm)]
      exact Or.inr (Or.inl rfl)
  · rintro (hc | hp | hy)
    · exact eq_of_table (hc.trans comb_table.symm) ▸ comb_elimination
    · exact eq_of_table (V:=pda) hp ▸ pda_elimination
    · exact eq_of_table (V:=yule) hy ▸ yule_elimination

private theorem example_cherries :
    clade comb 2 4 = 1/15 ∧ clade pda 2 4 = 1/9 ∧ clade yule 2 4 = 2/15 := by
  rw [pda_clade (by decide), yule_clade (by decide) (by decide)]
  rw [comb_clade_succ (by decide) 3, comb_clade_succ (by decide) 2,
    comb_clade_succ (by decide) 1, comb_clade_succ (by decide) 0]
  norm_num [show clade comb 2 0 = 1 by rw [clade], odd, fac, yuleClade, Nat.factorial]

/-- A global mixture of the three known families may cease to be Markov branching.
This test uses only the joint and marginal probabilities under the mixture. -/
theorem mixture_classification (A B C : Weights)
    (ha : A.q = combTable) (hb : B.q = pdaTable) (hc : C.q = yuleTable)
    (a b d : ℝ) (an : 0 ≤ a) (bn : 0 ≤ b) (dn : 0 ≤ d) (one : a+b+d=1) :
    MixtureElimination A B C a b d ↔ a=1 ∨ b=1 ∨ d=1 := by
  rw [eq_of_table (ha.trans comb_table.symm), eq_of_table (V:=pda) hb, eq_of_table (V:=yule) hc]
  constructor
  · intro h
    let t := Pattern.fork (.block 1) (.block 1)
    have e := h 2 (by decide) t
    rw [comb_elimination 2 (by decide), pda_elimination 2 (by decide), yule_elimination 2 (by decide)] at e
    change a*(clade comb 2 4 * _) + b*(clade pda 2 4 * _) + d*(clade yule 2 4 * _) = _ at e
    simp only [t, mass, leaves, Nat.reduceAdd, mul_one, example_quartets.1, example_quartets.2.1,
      example_quartets.2.2, example_cherries.1, example_cherries.2.1, example_cherries.2.2] at e
    have cov : 6*a*b + 15*a*d + 2*b*d = 0 := by
      linear_combination 2025*e + (30*d+15*b)*(one)
    have ab : a*b=0 := by nlinarith only [cov, mul_nonneg an bn, mul_nonneg an dn, mul_nonneg bn dn]
    have ad : a*d=0 := by nlinarith only [cov, mul_nonneg an bn, mul_nonneg an dn, mul_nonneg bn dn]
    have bd : b*d=0 := by nlinarith only [cov, mul_nonneg an bn, mul_nonneg an dn, mul_nonneg bn dn]
    rcases mul_eq_zero.mp ab with h | h <;> rcases mul_eq_zero.mp ad with j | j <;>
      rcases mul_eq_zero.mp bd with k | k <;> simp_all
  · rintro (h | h | h)
    · have b0 : b=0 := by linarith
      have d0 : d=0 := by linarith
      simpa [Elimination, MixtureElimination, h, b0, d0] using comb_elimination
    · have a0 : a=0 := by linarith
      have d0 : d=0 := by linarith
      simpa [Elimination, MixtureElimination, h, a0, d0] using pda_elimination
    · have a0 : a=0 := by linarith
      have b0 : b=0 := by linarith
      simpa [Elimination, MixtureElimination, h, a0, b0] using yule_elimination

end GroupElimination
