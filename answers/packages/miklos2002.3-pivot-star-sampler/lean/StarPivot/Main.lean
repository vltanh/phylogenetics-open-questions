import StarPivot.Defs

namespace StarPivot

open scoped BigOperators

theorem branch_recursion {A : Type} (p : BranchParams) (bg : A → ℝ)
    (sub : A → A → ℝ) (x y : List A) :
    branchLikelihood p bg sub x y =
      ((boundedTraces x.length y.length).map (traceWeight p bg sub x y)).sum := by
  sorry

theorem extinct_family_factor {k : ℕ} (delta : Fin k → ℝ) (rho : ℝ)
    (hρ : 0 ≤ rho ∧ rho < 1) (hδ : ∀ i, 0 ≤ delta i ∧ delta i ≤ 1) :
    (∑' r : ℕ, (rho * ∏ i, delta i) ^ r) = 1 / (1 - rho * ∏ i, delta i) := by
  sorry

theorem marked_consumption {k l : ℕ} (h : Fin k → Trace)
    (hlen : ∀ i, (h i).mortal.length = l) (i : Fin k) :
    ((markedMasks l h).filter fun col => decide (i ∈ col.2)).length =
      (h i).immortal + (((h i).mortal).map fun f =>
        f.newborns + if f.survival then 1 else 0).sum := by
  sorry

theorem pivot_factorization {X : Type} {k : ℕ} (p0 : X → ℝ)
    (ell : Fin k → X → ℝ) (pivot : Fin k) (m : ℝ) (q : X → ℝ)
    (hm : 0 < m) (hq : ∀ x, m * q x = p0 x * ell pivot x) (x : X) :
    p0 x * (∏ i, ell i x) = m * (q x * pivotWeight ell pivot x) := by
  sorry

theorem augmented_weight {X H : Type} {k : ℕ}
    (p0 q : X → ℝ) (ell : Fin k → X → ℝ) (trace : Fin k → X → H → ℝ)
    (pivot : Fin k) (m : ℝ) (hm : 0 < m)
    (hq : ∀ x, m * q x = p0 x * ell pivot x)
    (hEll : ∀ i x, 0 < ell i x)
    (x : X) (h : Fin k → H) :
    posterior q (pivotWeight ell pivot) x * traceConditional ell trace x h =
      (p0 x * ∏ i, trace i x (h i)) / (m * evidence q (pivotWeight ell pivot)) := by
  sorry

theorem kernel_law {X : Type} [Countable X] [DecidableEq X]
    (q w : X → ℝ) (hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (x : X) :
    law (kernel q w x) := by
  sorry

theorem detailed_balance {X : Type} [Countable X] [DecidableEq X]
    (q w : X → ℝ) (hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (x z : X) :
    posterior q w x * kernel q w x z = posterior q w z * kernel q w z x := by
  sorry

theorem kernel_minorization {X : Type} [Countable X] [DecidableEq X]
    (q w : X → ℝ) (hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (x z : X) :
    evidence q w * posterior q w z ≤ kernel q w x z := by
  sorry

theorem tv_convergence {X : Type} [Countable X] [DecidableEq X]
    (q w initial : X → ℝ) (hq : law q) (hinit : law initial)
    (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (s : ℕ) :
    tv (evolve (kernel q w) s initial) (posterior q w) ≤ (1 - evidence q w) ^ s := by
  sorry

theorem augmented_balance {X H : Type} [Countable X] [DecidableEq X] [Countable H]
    (q w : X → ℝ) (hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1)
    (refresh : X → H → ℝ) (hr : ∀ x, law (refresh x)) (u v : X × H) :
    (posterior q w u.1 * refresh u.1 u.2) * (kernel q w u.1 v.1 * refresh v.1 v.2) =
    (posterior q w v.1 * refresh v.1 v.2) * (kernel q w v.1 u.1 * refresh u.1 u.2) := by
  sorry

theorem tv_trace_refresh {X H : Type} [Countable X] [Countable H] (a b : X → ℝ)
    (ha : law a) (hb : law b) (refresh : X → H → ℝ) (hr : ∀ x, law (refresh x)) :
    tv (fun u : X × H => a u.1 * refresh u.1 u.2)
       (fun u : X × H => b u.1 * refresh u.1 u.2) = tv a b := by
  sorry

end StarPivot
