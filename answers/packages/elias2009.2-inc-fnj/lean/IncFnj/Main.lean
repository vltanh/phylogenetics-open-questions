import IncFnj.Defs

namespace IncFnj

open Finset

theorem clique_fits {n : ℕ} {trueD : Metric n} {obs : Observed n}
    {q f : ℝ} {a : Clade n}
    (hgood : Good trueD obs q f) (hclique : Clique obs q a) :
    Fits trueD obs f a := by
  sorry

theorem clique_square_bound {n : ℕ} (groups : Finset (Clade n))
    (hpartition : IsPartition groups) :
    (∑ a ∈ groups, a.card ^ 2) ≤ n ^ 2 := by
  sorry

theorem unrestricted_clique_recovery {n : ℕ} (solver : Components n)
    (target : Topology n) (trueD : Metric n) (obs : Observed n) (q0 f : ℝ)
    (groups : Finset (Clade n))
    (hsolver : CorrectOn solver target trueD obs q0 f)
    (hpartition : IsPartition groups) (hthreshold : f / 2 ≤ q0)
    (hgood : Good trueD obs (8 * q0) f)
    (hcliques : ∀ a ∈ groups, Clique obs (8 * q0) a) :
    assemble solver obs q0 groups = target := by
  sorry

theorem smaller_threshold {n : ℕ} {trueD : Metric n} {obs : Observed n}
    {q r f : ℝ} (hqr : q ≤ r) (hgood : Good trueD obs r f) :
    Good trueD obs q f := by
  sorry

theorem jc_pair_error (D s r f : ℝ) (hf : 0 < f)
    (hcorrelation : |JCDecay D - s| < JCMargin r f)
    (hshort : D ≤ r ∨ ∃ z : ℝ, JCDistance s = some z ∧ z ≤ r) :
    ∃ z : ℝ, JCDistance s = some z ∧ |D - z| < f / 2 := by
  sorry

theorem jc_budget_tail (n m : ℕ) (r f delta : ℝ) (hn : 3 ≤ n)
    (hf : 0 < f) (hd0 : 0 < delta) (hd1 : delta < 1)
    (hsample : JCBudget n r f delta ≤ (m : ℝ)) :
    (n : ℝ) * ((n - 1 : ℕ) : ℝ) * Real.exp (-(9 : ℝ) * m * JCMargin r f ^ 2 / 8) ≤ delta := by
  sorry

theorem recovery_on_jc_correlation_event {n : ℕ} (solver : Components n)
    (target : Topology n) (trueD : Metric n) (corr : Metric n)
    (q0 r f : ℝ) (groups : Finset (Clade n))
    (hsolver : CorrectOn solver target trueD
      (fun a b => JCDistance (corr a b)) q0 f)
    (hf : 0 < f) (hpartition : IsPartition groups) (hthreshold : f / 2 ≤ q0) (hr : 8 * q0 ≤ r)
    (hcliques : ∀ a ∈ groups, Clique (fun x y => JCDistance (corr x y)) (8 * q0) a)
    (hcorrelation : ∀ a b : Fin n, a ≠ b → |JCDecay (trueD a b) - corr a b| < JCMargin r f) :
    assemble solver (fun a b => JCDistance (corr a b)) q0 groups = target := by
  sorry

end IncFnj
