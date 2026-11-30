import Mathlib
open scoped BigOperators
namespace NonnegativeOLSChallenge
noncomputable section

def ip {P : Type*} [Fintype P] (r v : P → ℝ) : ℝ :=
  ∑ p, r p * v p

def rss {P : Type*} [Fintype P] (d x : P → ℝ) : ℝ :=
  ∑ p, (d p - x p)^2

def shift {P : Type*} (x v : P → ℝ) (t : ℝ) : P → ℝ :=
  fun p => x p + t * v p

def residual {P : Type*} (d x : P → ℝ) : P → ℝ := fun p => d p - x p

theorem rss_shift {P : Type*} [Fintype P] (d x v : P → ℝ) (t : ℝ) :
    rss d (shift x v t) = rss d x + (-2*t) * ip (residual d x) v + t^2 * ip v v := by
  sorry

theorem slope_nonpos (a b : ℝ) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ -2*t*a + t^2*b) : a ≤ 0 := by
  sorry

theorem positive_step_normal {P : Type*} [Fintype P] (d x v : P → ℝ)
    (h : ∀ t : ℝ, 0 < t → rss d x ≤ rss d (shift x v t)) :
    ip (residual d x) v ≤ 0 := by
  sorry

theorem two_sided_normal {P : Type*} [Fintype P] (d x v : P → ℝ)
    (h : ∀ t : ℝ, rss d x ≤ rss d (shift x v t)) :
    ip (residual d x) v = 0 := by
  sorry

theorem block_residual_zero {K : Type*} [Fintype K] (R : K → K → ℝ)
    (hdiag : ∀ i, R i i = 0)
    (hrow : ∀ i, ∑ j, R i j = 0)
    (hpair : ∀ i j, i ≠ j →
       (∑ k, R i k) + (∑ k, R j k) - 2*R i j ≤ 0) :
    ∀ i j, R i j = 0 := by
  sorry

theorem inner_combo {P E : Type*} [Fintype P] [Fintype E]
    (r : P → ℝ) (v : E → P → ℝ) (c : E → ℝ) :
    ip r (fun p => ∑ e, c e * v e p) = ∑ e, c e * ip r (v e) := by
  sorry

theorem inner_add {P : Type*} [Fintype P] (r u v : P → ℝ) :
    ip r (fun p => u p + v p) = ip r u + ip r v := by
  sorry

theorem refinement_least_squares {P E F : Type*}
    [Fintype P] [Fintype E] [Fintype F]
    (d x : P → ℝ) (old : E → P → ℝ) (new : F → P → ℝ)
    (k : F → ℕ) (R : (f : F) → Fin (k f) → Fin (k f) → ℝ)
    (S : (f : F) → Finset (Fin (k f)))
    (hold : ∀ e, ip (residual d x) (old e) = 0)
    (hdiag : ∀ f i, R f i i = 0)
    (hrow : ∀ f i, ∑ j, R f i j = 0)
    (hpair : ∀ f i j, i ≠ j →
       (∑ z, R f i z) + (∑ z, R f j z) - 2*R f i j ≤ 0)
    (hnew : ∀ f, ip (residual d x) (new f) =
        ∑ i ∈ S f, ∑ j ∈ Finset.univ \ S f, R f i j) :
    ∀ (a : E → ℝ) (b : F → ℝ),
      rss d x ≤ rss d (fun p => x p + ((∑ e, a e * old e p) +
                                             (∑ f, b f * new f p))) := by
  sorry

theorem pendant_nonnegative (l a b u v w : ℝ)
    (h1 : l+a = u) (h2 : l+b = v) (h3 : a+b = w)
    (htri : w ≤ u+v) : 0 ≤ l := by
  sorry

theorem triplet_counterexample :
    (∃ a b c : ℝ, a+b=1 ∧ a+c=1 ∧ b+c=3) ∧
    (∀ a b c : ℝ, a+b=1 → a+c=1 → b+c=3 → a = -1/2) := by
  sorry

theorem quartet_counterexample :
    (∃ a b c d e : ℝ, a+b=3 ∧ c+d=3 ∧ a+c+e=2 ∧
      a+d+e=2 ∧ b+c+e=2 ∧ b+d+e=2) ∧
    (∀ a b c d e : ℝ, 0 ≤ e →
      ¬ ((a+b=3 ∧ c+d=3 ∧ a+c+e=2 ∧ a+d+e=2 ∧ b+c+e=2 ∧ b+d+e=2) ∨
         (a+c=2 ∧ b+d=2 ∧ a+b+e=3 ∧ c+d+e=3 ∧ a+d+e=2 ∧ b+c+e=2) ∨
         (a+d=2 ∧ b+c=2 ∧ a+b+e=3 ∧ c+d+e=3 ∧ a+c+e=2 ∧ b+d+e=2))) := by
  sorry

end
end NonnegativeOLSChallenge
