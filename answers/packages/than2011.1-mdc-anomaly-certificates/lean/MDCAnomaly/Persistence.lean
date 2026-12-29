module

public import MDCAnomaly.Ideal
public import MDCAnomaly.Size

@[expose] public section
namespace MDCAnomaly
open MDCAnomaly.Tree

theorem bounded_residual (K : Tree) (k n : ℕ) (P : Fin n → ℝ) (G : Fin n → Tree)
    (hp : ∀ i, 0 ≤ P i) (hn : ∑ i, P i = 1)
    (hg : ∀ i, valid (G i) ∧ taxa (G i) = taxa (fork core K)) :
    boundedLaw K k (fun t => ∑ i, P i * dcCost (G i) t) := by
  intro t ht he
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Nat.cast_nonneg _)
  · calc
      _ ≤ ∑ i, P i * bound k := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hp i)
        have hh := cost_bound (G i) t (hg i).1 ((hg i).2.trans he.symm).subset
        rw [ht, show k+5-1 = k+4 by omega, show k+5-2 = k+3 by omega] at hh
        rw [bound, le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
        exact_mod_cast hh
      _ = _ := by rw [← Finset.sum_mul, hn, one_mul]

private theorem failure_bound (q : ℝ) (h : 0 < q) (h' : q < 1) (k : ℕ) :
    1 - (1-q)^k ≤ k*q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hh := pow_le_one₀ (n := k) (sub_nonneg.mpr h'.le) (sub_le_self 1 h.le)
    linarith [mul_le_mul_of_nonneg_right hh h.le]

theorem survival_budget (k : ℕ) (hk : 0 < k) :
    0 < survival k ∧ survival k < 1 ∧ 0 ≤ failure k ∧ failure k ≤ 1 ∧
      failure k ≤ k * survival k ∧ 2 * bound k * failure k ≤ (gamma : ℝ) / 2 := by
  have hg : 0 < (gamma : ℝ) := by exact_mod_cast gamma_positive
  have hl : (gamma : ℝ) < 1 := by exact_mod_cast gamma_below_local_margin.2
  have hm : 1 ≤ bound k := by unfold bound; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hm0 : 0 < bound k := by linarith
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have ha : 0 < survival k := (padding_error_budget _ _ _ hm0 hk0 hg).1
  have hb : survival k < 1 := by
    have he := mul_le_mul hm hk1 (by norm_num) hm0.le
    rw [survival, div_lt_iff₀ (by positivity)]
    linarith
  have hc := sub_nonneg.mpr hb.le
  have hd : failure k ≤ k * survival k := failure_bound _ ha hb _
  refine ⟨ha, hb, sub_nonneg.mpr (pow_le_one₀ hc (sub_le_self _ ha.le)),
    sub_le_self _ (pow_nonneg hc _), hd, ?_⟩
  rw [← padding_error_identity (bound k) k gamma hm0 hk0]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

private theorem transfer_margin (K a b : Tree) (k : ℕ) (hk : 0 < k) (bad : Tree → ℝ)
    (ha : (gamma : ℝ) ≤ (meanCost (ideal K) a : ℝ) - meanCost (ideal K) b)
    (hb : -bound k ≤ bad a - bad b) :
    (gamma : ℝ)/2 ≤ mixed K (failure k) bad a - mixed K (failure k) bad b := by
  obtain ⟨_, _, hl, hu, _, hm⟩ := survival_budget k hk
  have hg : (gamma : ℝ) < 1 := by exact_mod_cast gamma_below_local_margin.2
  have hw : 1 ≤ bound k := by unfold bound; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hs := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu)
  have ht := mul_le_mul_of_nonneg_left hb hl
  have he := mul_le_mul_of_nonneg_left (hg.le.trans hw) hl
  unfold mixed
  linarith

theorem block_persistence (K : Tree) (k : ℕ) (hk : 0 < k) (hv : block K)
    (hn : leaves K = k+1) (bad : Tree → ℝ) (hb : boundedLaw K k bad) :
    let F := mixed K (failure k) bad
    (gamma : ℝ)/2 ≤ F (fork core K) - F (substBlock K rival) ∧
      ∀ t ∈ nniMoves (fork core K), (gamma : ℝ)/2 ≤ F t - F (fork core K) := by
  have hs : leaves (fork core K) = k+5 := by rw [leaves, hn, show leaves core = 4 from rfl]; omega
  have hr : leaves (substBlock K rival) = k+5 := by
    simp [rival, substBlock, leaves, hn]
    omega
  have hv' : good rival := by simp only [good, rival, reference, valid, taxa]; decide +kernel
  have hv'' : valid (fork core K) :=
    ⟨by simp only [core, valid, taxa]; decide +kernel, hv.1, hv.2.symm⟩
  have h := hb _ hs rfl
  obtain ⟨he, hu⟩ := ideal_margins K hv
  dsimp only
  constructor
  · apply transfer_margin _ _ _ k hk
    · exact_mod_cast he.ge
    · linarith [(hb _ hr (expanded_taxa K rival hv')).2, h.1]
  · intro t ht
    apply transfer_margin _ _ _ k hk
    · have h' := gamma_below_local_margin.1.le.trans (hu t ht)
      exact_mod_cast h'
    · have ht' := hb t ((nni_leaves _ _ ht).trans hs) (nni_crosses _ _ hv'' ht).1
      linarith [ht'.1,h.2]

theorem every_size (k : ℕ) (hk : 0 < k) :
    ∃ K, block K ∧ leaves (fork core K) = k+5 ∧
      ∀ bad, boundedLaw K k bad →
        let F := mixed K (failure k) bad
        F (substBlock K rival) < F (fork core K) ∧
          ∀ t ∈ nniMoves (fork core K), F (fork core K) < F t := by
  obtain ⟨hv,hn⟩ := comb_block k
  refine ⟨comb k, hv, by rw [leaves, hn, show leaves core = 4 from rfl]; omega, ?_⟩
  intro bad hb
  obtain ⟨ha,hj⟩ := block_persistence _ _ hk hv hn bad hb
  have hg : 0 < (gamma : ℝ) := by exact_mod_cast gamma_positive
  dsimp only
  exact ⟨by linarith, fun t ht => by linarith [hj t ht]⟩

end MDCAnomaly
