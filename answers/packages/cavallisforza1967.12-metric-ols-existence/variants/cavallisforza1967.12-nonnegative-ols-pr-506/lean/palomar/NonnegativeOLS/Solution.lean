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
  unfold rss shift ip residual
  calc
    _ = ∑ p, ((d p-x p)^2 + (-2*t)*((d p-x p)*v p) + t^2*(v p*v p)) := by
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

theorem slope_nonpos (a b : ℝ) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ -2*t*a + t^2*b) : a ≤ 0 := by
  by_contra! ha
  let t := a / (b+1)
  have hb1 : 0 < b+1 := by linarith
  have ht : 0 < t := div_pos ha hb1
  have he : t*(b+1) = a := by
    dsimp [t]
    field_simp
  have htb : t*b < a := by nlinarith
  have hn : t*(t*b-2*a) < 0 := mul_neg_of_pos_of_neg ht (by linarith)
  have hz := h t ht
  nlinarith

theorem positive_step_normal {P : Type*} [Fintype P] (d x v : P → ℝ)
    (h : ∀ t : ℝ, 0 < t → rss d x ≤ rss d (shift x v t)) :
    ip (residual d x) v ≤ 0 := by
  have hb : 0 ≤ ip v v := by
    unfold ip
    exact Finset.sum_nonneg (fun p _ => mul_self_nonneg (v p))
  apply slope_nonpos _ _ hb
  intro t ht
  have hh := h t ht
  rw [rss_shift] at hh
  linarith

theorem two_sided_normal {P : Type*} [Fintype P] (d x v : P → ℝ)
    (h : ∀ t : ℝ, rss d x ≤ rss d (shift x v t)) :
    ip (residual d x) v = 0 := by
  have hp := positive_step_normal d x v (fun t _ => h t)
  have hb : 0 ≤ ip v v := by
    unfold ip
    exact Finset.sum_nonneg (fun p _ => mul_self_nonneg (v p))
  have hn : -ip (residual d x) v ≤ 0 := by
    apply slope_nonpos _ _ hb
    intro t ht
    have hh := h (-t)
    rw [rss_shift] at hh
    nlinarith only [hh]
  linarith

theorem block_residual_zero {K : Type*} [Fintype K] (R : K → K → ℝ)
    (hdiag : ∀ i, R i i = 0)
    (hrow : ∀ i, ∑ j, R i j = 0)
    (hpair : ∀ i j, i ≠ j →
       (∑ k, R i k) + (∑ k, R j k) - 2*R i j ≤ 0) :
    ∀ i j, R i j = 0 := by
  classical
  have hp : ∀ i j, 0 ≤ R i j := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [hdiag]
    · have hh := hpair i j hij
      rw [hrow i, hrow j] at hh
      linarith
  intro i j
  have hle : R i j ≤ ∑ k, R i k :=
    Finset.single_le_sum (fun k _ => hp i k) (Finset.mem_univ j)
  rw [hrow i] at hle
  exact le_antisymm hle (hp i j)

theorem inner_combo {P E : Type*} [Fintype P] [Fintype E]
    (r : P → ℝ) (v : E → P → ℝ) (c : E → ℝ) :
    ip r (fun p => ∑ e, c e * v e p) = ∑ e, c e * ip r (v e) := by
  classical
  unfold ip
  calc
    _ = ∑ p, ∑ e, c e * (r p * v e p) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

theorem inner_add {P : Type*} [Fintype P] (r u v : P → ℝ) :
    ip r (fun p => u p + v p) = ip r u + ip r v := by
  simp only [ip, mul_add, Finset.sum_add_distrib]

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
  classical
  have hz : ∀ f i j, R f i j = 0 := fun f =>
    block_residual_zero (R f) (hdiag f) (hrow f) (hpair f)
  have hn : ∀ f, ip (residual d x) (new f) = 0 := by
    intro f
    rw [hnew]
    simp [hz]
  intro a b
  let v : P → ℝ := fun p => (∑ e, a e * old e p) + (∑ f, b f * new f p)
  have hv : ip (residual d x) v = 0 := by
    dsimp [v]
    rw [inner_add, inner_combo, inner_combo]
    simp [hold, hn]
  have hb : 0 ≤ ip v v := by
    unfold ip
    exact Finset.sum_nonneg (fun p _ => mul_self_nonneg (v p))
  have he := rss_shift d x v 1
  rw [hv] at he
  have hh : rss d x ≤ rss d (shift x v 1) := by linarith
  change rss d x ≤ rss d (fun p => x p + 1 * v p) at hh
  simpa only [one_mul, v] using hh

theorem pendant_nonnegative (l a b u v w : ℝ)
    (h1 : l+a = u) (h2 : l+b = v) (h3 : a+b = w)
    (htri : w ≤ u+v) : 0 ≤ l := by linarith

theorem triplet_counterexample :
    (∃ a b c : ℝ, a+b=1 ∧ a+c=1 ∧ b+c=3) ∧
    (∀ a b c : ℝ, a+b=1 → a+c=1 → b+c=3 → a = -1/2) := by
  constructor
  · exact ⟨-1/2, 3/2, 3/2, by norm_num, by norm_num, by norm_num⟩
  · intro a b c h1 h2 h3
    linarith

theorem quartet_counterexample :
    (∃ a b c d e : ℝ, a+b=3 ∧ c+d=3 ∧ a+c+e=2 ∧
      a+d+e=2 ∧ b+c+e=2 ∧ b+d+e=2) ∧
    (∀ a b c d e : ℝ, 0 ≤ e →
      ¬ ((a+b=3 ∧ c+d=3 ∧ a+c+e=2 ∧ a+d+e=2 ∧ b+c+e=2 ∧ b+d+e=2) ∨
         (a+c=2 ∧ b+d=2 ∧ a+b+e=3 ∧ c+d+e=3 ∧ a+d+e=2 ∧ b+c+e=2) ∨
         (a+d=2 ∧ b+c=2 ∧ a+b+e=3 ∧ c+d+e=3 ∧ a+c+e=2 ∧ b+d+e=2))) := by
  constructor
  · refine ⟨3/2, 3/2, 3/2, 3/2, -1, ?_⟩
    norm_num
  · intro a b c d e he h
    rcases h with h | h | h
    · rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
      linarith
    · rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
      linarith
    · rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
      linarith

end
end NonnegativeOLSChallenge
