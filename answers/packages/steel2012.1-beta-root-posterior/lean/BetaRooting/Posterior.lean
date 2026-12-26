import BetaRooting.Phase

namespace BetaRooting
open Finset

lemma total_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) : 0 < ∑ i, s i := by
  exact sum_pos (fun i hi => hs i) univ_nonempty

theorem posterior_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) : ∑ i, posterior s i = 1 := by
  unfold posterior
  rw [← sum_div]
  exact div_self (ne_of_gt (total_pos hs))

theorem posterior_scale {ι : Type*} [Fintype ι]
    (s : ι → ℝ) {c : ℝ} (hc : c ≠ 0) (i : ι) :
    posterior (fun j => c * s j) i = posterior s i := by
  unfold posterior
  rw [← mul_sum]
  exact mul_div_mul_left _ _ hc

/-- The posterior obtained from the actual Gibbs likelihood is exactly the
posterior obtained from the linear-time scoring factors. -/
theorem beta_root_posterior {ι α : Type} [Fintype ι]
    {b : ℝ} (hb : 0 < b) (rooting : ι → Tree α) (n : ℕ)
    (hn : ∀ i, (rooting i).leaves = n) (e : ι) :
    posterior (fun i => Tree.mass (weight b) (normalizer b) (rooting i)) e =
      posterior (fun i => Tree.score (psi b) (rooting i)) e := by
  have hw : weight b n ≠ 0 := ne_of_gt (rising_pos hb (n - 1))
  have heq : (fun i => Tree.mass (weight b) (normalizer b) (rooting i)) =
      (fun i => (1 / weight b n) * Tree.score (psi b) (rooting i)) := by
    funext i
    rw [Tree.beta_mass_score hb, hn i]
    ring
  rw [heq]
  exact posterior_scale _ (one_div_ne_zero hw) e

/-- PDA has the uniform root posterior on any equal-leaf-count candidate family. -/
theorem pda_root_posterior {ι α : Type} [Fintype ι]
    (rooting : ι → Tree α) (n : ℕ)
    (hn : ∀ i, (rooting i).leaves = n) (e : ι) :
    posterior (fun i => Tree.score (psi (1 / 2)) (rooting i)) e =
      1 / (Fintype.card ι : ℝ) := by
  have hc : (1 / 2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have heq : (fun i => Tree.score (psi (1 / 2)) (rooting i)) =
      (fun _ : ι => (1 / 2 : ℝ) ^ (n - 1) * 1) := by
    funext i
    rw [Tree.score_pda, hn i, mul_one]
  rw [heq, posterior_scale (fun _ : ι => 1) hc]
  simp [posterior]

/-- No randomized estimator can improve conditional exact-root accuracy on MAP. -/
theorem map_optimal {ι : Type*} [Fintype ι] [Nonempty ι]
    {s choice : ι → ℝ} (hs : ∀ i, 0 < s i)
    (hc : ∀ i, 0 ≤ choice i) (hcs : ∑ i, choice i = 1)
    (best : ι) (hbest : ∀ i, s i ≤ s best) :
    success s choice ≤ posterior s best := by
  have hp : ∀ i, posterior s i ≤ posterior s best := by
    intro i
    exact div_le_div_of_nonneg_right (hbest i) (le_of_lt (total_pos hs))
  unfold success
  calc
    (∑ i, choice i * posterior s i) ≤ ∑ i, choice i * posterior s best :=
      sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hp i) (hc i))
    _ = (∑ i, choice i) * posterior s best := (sum_mul _ _ _).symm
    _ = posterior s best := by rw [hcs, one_mul]

theorem map_attained {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) (best : ι) :
    success s (fun i => if i = best then 1 else 0) = posterior s best := by
  simp [success]

/-- Exchange proof for a set consisting of highest posterior masses. -/
theorem threshold_set_maximal {ι : Type*} [DecidableEq ι]
    (s : ι → ℝ) (a c : Finset ι) (q : ℝ)
    (hq : 0 ≤ q) (ha : ∀ i ∈ a, q ≤ s i)
    (ho : ∀ i, i ∉ a → s i ≤ q) (hcard : c.card ≤ a.card) :
    ∑ i ∈ c, s i ≤ ∑ i ∈ a, s i := by
  have hl : (a \ c).card • q ≤ ∑ i ∈ a \ c, s i :=
    card_nsmul_le_sum _ _ _ (fun i hi => ha i (mem_sdiff.mp hi).1)
  have hr : (∑ i ∈ c \ a, s i) ≤ (c \ a).card • q :=
    sum_le_card_nsmul _ _ _ (fun i hi => ho i (mem_sdiff.mp hi).2)
  have hca := card_sdiff_add_card_inter c a
  have hac := card_sdiff_add_card_inter a c
  have hi : (c ∩ a).card = (a ∩ c).card := by rw [inter_comm]
  have hc' : (c \ a).card ≤ (a \ c).card := by omega
  have hmul : (c \ a).card • q ≤ (a \ c).card • q := by
    simp only [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') hq
  have hs1 := sum_inter_add_sum_sdiff c a s
  have hs2 := sum_inter_add_sum_sdiff a c s
  rw [inter_comm c a] at hs1
  linarith

/-- A checkable certificate for a minimum-cardinality posterior coverage set.
`a` is the prefix just before crossing the requested mass; `c` is that prefix
with one more highest-mass edge. -/
theorem minimum_cardinality_coverage {ι : Type*} [DecidableEq ι]
    (s : ι → ℝ) (a c : Finset ι) (q target : ℝ)
    (hq : 0 ≤ q) (ha : ∀ i ∈ a, q ≤ s i)
    (ho : ∀ i, i ∉ a → s i ≤ q)
    (hcard : c.card = a.card + 1)
    (hbefore : (∑ i ∈ a, s i) < target)
    (hcover : target ≤ ∑ i ∈ c, s i) :
    target ≤ ∑ i ∈ c, s i ∧
      ∀ d : Finset ι, (target ≤ ∑ i ∈ d, s i) → c.card ≤ d.card := by
  refine ⟨hcover, ?_⟩
  intro d hd
  by_contra h
  have hsmall : d.card ≤ a.card := by omega
  have hm := threshold_set_maximal s a d q hq ha ho hsmall
  linarith

end BetaRooting
