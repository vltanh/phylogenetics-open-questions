module
public import GuideSP.Density
@[expose] public noncomputable section
namespace GuideSP
open Finset
open scoped Classical

variable {I A : Type} [Fintype I] {p : I → ℝ}

theorem productDist {K : Type} [Fintype K] (d : A → A → ℝ) (e : List A → List A → ℝ)
    (hd : Dist d) (he : Dist e) :
    Dist (discrepancy (K := K) d e) := by
  constructor
  · intro x y
    exact add_nonneg (sum_nonneg fun _ _ => hd.nonneg _ _) (sum_nonneg fun _ _ => he.nonneg _ _)
  · intro x
    simp [discrepancy,hd.refl,he.refl]
  · intro x y
    unfold discrepancy
    exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => hd.sym _ _)
      (sum_congr rfl fun _ _ => he.sym _ _)
  intro x y z
  unfold discrepancy
  rw [add_add_add_comm (∑ i, d (z.symbol i) (x.symbol i)),← sum_add_distrib,← sum_add_distrib]
  exact add_le_add (sum_le_sum fun _ _ => hd.via _ _ _) (sum_le_sum fun _ _ => he.via _ _ _)

theorem transfer (p : I → ℝ) (hp : Law p) (m : A → A → ℝ) (hm : Dist m)
    (a P Q : A) (x : I → A) (cost : I → ℝ) (bound : I → ℝ)
    (first : ∀ i, m a (x i) ≤ cost i)
    (second : ∀ i, m Q (x i) ≤ bound i)
    (E : I → ℝ) (extend : ∀ i, E i ≤ m a (x i) + m P (x i)) :
    avg p E ≤ avg p cost + avg p bound + m P Q := by
  have h (i : I) : E i ≤ cost i + bound i + m P Q := by
    linarith [first i, second i,extend i,hm.via P (x i) Q,hm.sym Q P]
  have s := avg_mono hp h
  simpa only [add_avg,avg_const hp] using s

theorem slotSteps {n : ℕ} (edge : ℕ → ℕ → ℕ → ℝ) (pot : ℕ → ℕ → ℝ)
    (path : ℕ → ℕ) (start : pot 0 (path 0) = 0)
    (step : ∀ i, i < n → pot i (path i) + edge i (path i) (path (i+1)) ≤
      pot (i+1) (path (i+1))) :
    (∑ i ∈ range n, edge i (path i) (path (i+1))) ≤ pot n (path n) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [sum_range_succ]
    exact (add_le_add_left (ih fun i h => step i (by omega)) _).trans (step n (by omega))

theorem stability (m : A → A → ℝ) (a P Q : A)
    (d α L : ℝ) (maximum : m P Q - L*(m a Q - d) ≤ α)
    (actual : ℝ) (projection : m a Q = actual) :
    m P Q ≤ α + L*(actual-d) := by
  rw [← projection]
  linarith

end GuideSP
