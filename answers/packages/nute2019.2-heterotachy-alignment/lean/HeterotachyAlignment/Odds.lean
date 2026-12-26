module
public import HeterotachyAlignment.Parity
import HeterotachyAlignment.Positive

@[expose] public noncomputable section
namespace HeterotachyAlignment
open Finset

private lemma proper_block (P : Alignment) (ok : IsPartition P) (other : P ≠ allHomologous)
    (S : Finset Leaf) (hs : S ∈ P) : S ≠ univ := by
  rintro rfl
  apply other
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hs, ?_⟩
  intro T ht
  obtain ⟨i, hi⟩ := ok.1 T ht
  exact (ok.2 i).unique ⟨ht, hi⟩ ⟨hs, mem_univ _⟩

private lemma denom_pos {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (prior : AlignmentPrior) (x : Pattern α) :
    0 < ∑ P ∈ univ.erase allHomologous, prior.mass P * ∏ S ∈ P, baseline M S x := by
  obtain ⟨Q, hQ, hw⟩ := prior.positive_other
  refine sum_pos' (fun P _ => mul_nonneg (prior.nonnegative P) ?_) ?_
  · exact (prod_pos (fun S _ => baseline_pos M S x)).le
  · exact ⟨Q, mem_erase.mpr ⟨hQ, mem_univ _⟩, mul_pos hw (prod_pos fun S _ => baseline_pos M S x)⟩

theorem fixed_alternatives {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (prior : AlignmentPrior) (x : Pattern α) :
    (∑ P ∈ univ.erase allHomologous, prior.mass P * ∏ S ∈ P, mixed M σ S x) =
    ∑ P ∈ univ.erase allHomologous, prior.mass P * ∏ S ∈ P, baseline M S x := by
  refine sum_congr rfl fun P hp => ?_
  rcases (prior.nonnegative P).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  congr 1
  refine prod_congr rfl fun S hS => proper_marginals M σ hs S ?_ x
  exact proper_block P (prior.valid P h) (mem_erase.mp hp).1 S hS

theorem odds_multiplier {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (prior : AlignmentPrior) (x : Pattern α) :
    odds prior (mixed M σ) x / odds prior (baseline M) x =
      mixed M σ Finset.univ x / baseline M Finset.univ x := by
  unfold odds
  rw [fixed_alternatives M σ hs prior x]
  have hp := prior.positive_full
  have hb := baseline_pos M univ x
  have hd := denom_pos M prior x
  field_simp

theorem constant_posterior_order {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (prior : AlignmentPrior) (b : α) :
    posteriorOfFull prior (mixed M (-1)) (fun _ => b) <
      posteriorOfFull prior (baseline M) (fun _ => b) ∧
    posteriorOfFull prior (baseline M) (fun _ => b) <
      posteriorOfFull prior (mixed M 1) (fun _ => b) := by
  let x : Pattern α := fun _ => b
  let d := ∑ P ∈ univ.erase allHomologous, prior.mass P * ∏ S ∈ P, baseline M S x
  let f := fun y : ℝ => prior.mass allHomologous * y / d
  have step (y z : ℝ) (hy : 0 < y) (hlt : y < z) :
      f y / (1 + f y) < f z / (1 + f z) := by
    have hd : 0 < d := denom_pos M prior x
    have hi := prior.positive_full
    have hf : f y < f z := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hi) hd
    have hf' : 0 < f y := div_pos (mul_pos hi hy) hd
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  have pos := constant_interaction_pos M b
  have L : mixed M (-1) univ x < baseline M univ x := by
    rw [full_interaction M (-1) (Or.inl rfl)]
    dsimp [x]
    linarith
  have R : baseline M univ x < mixed M 1 univ x := by
    rw [full_interaction M 1 (Or.inr rfl)]
    dsimp [x]
    linarith
  unfold posteriorOfFull odds
  rw [fixed_alternatives M (-1) (Or.inl rfl) prior,
    fixed_alternatives M 1 (Or.inr rfl) prior]
  exact ⟨step _ _ (mixed_pos M (-1) (Or.inl rfl) _ _) L, step _ _ (baseline_pos M _ _) R⟩

theorem column_product {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) {ι : Type} (J : Finset ι)
    (S : ι → Finset Leaf) (x : ι → Pattern α) :
    (∏ j ∈ J, mixed M σ (S j) (x j)) / (∏ j ∈ J, baseline M (S j) (x j)) =
      ∏ j ∈ J with S j = univ,
        (1 + σ * interaction M (x j) / baseline M univ (x j)) := by
  rw [← prod_div_distrib, prod_filter]
  refine prod_congr rfl fun j _ => ?_
  split
  · rename_i hj
    rw [hj, full_interaction M σ hs, add_div, div_self (baseline_pos M univ (x j)).ne']
  · rename_i hj
    rw [proper_marginals M σ hs _ hj, div_self (baseline_pos M (S j) (x j)).ne']

end HeterotachyAlignment
