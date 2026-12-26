module
public import HeterotachyAlignment.Defs

@[expose] public noncomputable section
namespace HeterotachyAlignment

private lemma frequency_lt_one {α : Type} [Fintype α] (M : QuartetModel α) (b : α) :
    M.freq b < 1 := by
  let _ : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp M.alphabet_size
  obtain ⟨a, h⟩ := exists_ne b
  rw [← M.freq_sum]
  exact Finset.single_lt_sum h (Finset.mem_univ b) (Finset.mem_univ a)
    (M.freq_pos a) (fun c _ _ => (M.freq_pos c).le)

private lemma kernel_pos {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (u : ℝ) (lo : 0 < u) (hi : u < 1) (a b : α) : 0 < kernel M.freq u a b := by
  have eq : kernel M.freq u a b = (1 - u) * M.freq b + u * (if a = b then 1 else 0) := by
    unfold kernel centered
    ring
  rw [eq]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hi) (M.freq_pos b))
    (mul_nonneg lo.le (by split <;> norm_num))

private lemma emission_pos {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (u : Leaf → ℝ) (hu : ∀ i, 0 < u i ∧ u i < 1) (S : Finset Leaf) (x : Pattern α) :
    0 < emission M u S x := by
  let _ : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp M.alphabet_size
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro a _
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro b _
  exact mul_pos (mul_pos (M.freq_pos a) (kernel_pos M M.inner M.inner_pos M.inner_lt_one a b))
    (Finset.prod_pos fun i _ => kernel_pos M (u i) (hu i).1 (hu i).2 _ _)

theorem baseline_pos {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (S : Finset Leaf) (x : Pattern α) : 0 < baseline M S x := by
  apply emission_pos
  intro i
  constructor <;> linarith [M.pendant_lower i, M.pendant_upper i, M.delta_pos i]

private lemma sign_cases (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (z : Fin 3 → Bool) (i : Leaf) :
    pendantSign σ z i = 1 ∨ pendantSign σ z i = -1 := by
  have bit (b : Bool) : |bitSign b| = 1 := by cases b <;> simp [bitSign]
  have parity : |σ| = 1 := (abs_eq zero_le_one).mpr hs.symm
  apply (abs_eq zero_le_one).mp
  unfold pendantSign
  split
  · exact bit _
  · simp [abs_mul, parity, Finset.abs_prod, bit]

theorem mixed_pos {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (S : Finset Leaf) (x : Pattern α) :
    0 < mixed M σ S x := by
  apply div_pos _ (by norm_num : (0 : ℝ) < 8)
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro z _
  apply emission_pos
  intro i
  rcases sign_cases σ hs z i with eq | eq <;> rw [eq] <;> constructor <;>
    linarith [M.pendant_lower i, M.pendant_upper i, M.delta_pos i]

theorem constant_interaction_pos {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (b : α) :
    0 < interaction M (fun _ => b) := by
  have sq (a : α) : 0 < centered M.freq a b ^ 2 := by
    apply sq_pos_of_ne_zero
    unfold centered
    split
    · exact (sub_pos.mpr (frequency_lt_one M b)).ne'
    · exact sub_ne_zero.mpr (M.freq_pos b).ne
  have ne : (Finset.univ : Finset α).Nonempty := ⟨b, Finset.mem_univ _⟩
  apply mul_pos (Finset.prod_pos fun i _ => M.delta_pos i)
  apply Finset.sum_pos _ ne
  intro a _
  apply Finset.sum_pos _ ne
  intro c _
  apply mul_pos (mul_pos (M.freq_pos a) (kernel_pos M M.inner M.inner_pos M.inner_lt_one a c))
  rw [Fin.prod_univ_four]
  change 0 < centered M.freq a b * centered M.freq a b * centered M.freq c b * centered M.freq c b
  rw [mul_assoc _ (centered M.freq c b), ← pow_two, ← pow_two]
  exact mul_pos (sq a) (sq c)

theorem kernel_normalized {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (u : ℝ) (a : α) :
    ∑ b, kernel M.freq u a b = 1 := by
  simp [kernel, centered, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    M.freq_sum]

theorem kernel_stationary {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (u : ℝ) (b : α) :
    ∑ a, M.freq a * kernel M.freq u a b = M.freq b := by
  have expand (a : α) : M.freq a * kernel M.freq u a b =
      M.freq a * ((1 - u) * M.freq b) + u * (if a = b then M.freq a else 0) := by
    unfold kernel centered
    split <;> ring
  simp only [expand, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    M.freq_sum, Fintype.sum_ite_eq']
  ring

theorem emission_singleton {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (u : Leaf → ℝ) (i : Leaf) (x : Pattern α) :
    emission M u {i} x = M.freq (x i) := by
  simp only [emission, Finset.prod_singleton, parentState]
  by_cases h : i.val < 2
  · simp only [ite_eq_left h, ← Finset.sum_mul, ← Finset.mul_sum,
      kernel_normalized, mul_one, kernel_stationary]
  · simp only [ite_eq_right h]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, kernel_stationary]

theorem baseline_singleton {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (i : Leaf) (x : Pattern α) : baseline M {i} x = M.freq (x i) := by
  exact emission_singleton M M.pendant i x

theorem mixed_singleton {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (i : Leaf) (x : Pattern α) : mixed M σ {i} x = M.freq (x i) := by
  norm_num [mixed, emission_singleton, Fintype.card_fun]

private lemma product_marginal {α : Type} [Fintype α] [DecidableEq α]
    (P : Leaf → α → ℝ) (normalized : ∀ i, ∑ y, P i y = 1)
    (S : Finset Leaf) (x : Pattern α) :
    (∑ y : Pattern α with ∀ i ∈ S, y i = x i, ∏ i, P i (y i)) = ∏ i ∈ S, P i (x i) := by
  let f (i : Leaf) (b : α) := if i ∈ S ∧ b ≠ x i then 0 else P i b
  have row (i : Leaf) : (∑ b, f i b) = if i ∈ S then P i (x i) else 1 := by
    by_cases h : i ∈ S
    · rw [ite_eq_left h, Finset.sum_eq_single_of_mem (x i) (Finset.mem_univ _)]
      · simp [f]
      · intro b _ hb
        simp [f, h, hb]
    · simp [f, h, normalized]
  have total (y : Pattern α) : (∏ i, f i (y i)) =
      if ∀ i ∈ S, y i = x i then ∏ i, P i (y i) else 0 := by
    by_cases h : ∀ i ∈ S, y i = x i
    · rw [ite_eq_left h]
      apply Finset.prod_congr rfl
      intro i _
      exact ite_eq_right (fun bad => bad.2 (h i bad.1))
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hi, diff⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi, diff])
  rw [Finset.sum_filter]
  simp_rw [← total]
  rw [← Fintype.prod_sum f]
  simp_rw [row]
  rw [← Finset.prod_filter]
  simp

theorem emission_marginal {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (u : Leaf → ℝ) (S : Finset Leaf) (x : Pattern α) :
    (∑ y : Pattern α with ∀ i ∈ S, y i = x i, emission M u Finset.univ y) = emission M u S x := by
  unfold emission
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum]
  exact congrArg (fun r => M.freq a * kernel M.freq M.inner a b * r)
    (product_marginal (fun i y => kernel M.freq (u i) (parentState a b i) y)
      (fun i => kernel_normalized M (u i) (parentState a b i)) S x)

theorem emission_normalized {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (u : Leaf → ℝ) :
    ∑ x : Pattern α, emission M u Finset.univ x = 1 := by
  let _ : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp M.alphabet_size
  obtain ⟨x⟩ := (inferInstance : Nonempty (Pattern α))
  have empty : emission M u ∅ x = 1 := by
    simp only [emission, Finset.prod_empty, mul_one, ← Finset.mul_sum,
      kernel_normalized, M.freq_sum]
  simpa [empty] using emission_marginal M u ∅ x

theorem baseline_marginal {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (S : Finset Leaf) (x : Pattern α) :
    (∑ y : Pattern α with ∀ i ∈ S, y i = x i, baseline M Finset.univ y) = baseline M S x := by
  exact emission_marginal M M.pendant S x

theorem mixed_marginal {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (S : Finset Leaf) (x : Pattern α) :
    (∑ y : Pattern α with ∀ i ∈ S, y i = x i, mixed M σ Finset.univ y) = mixed M σ S x := by
  unfold mixed
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [emission_marginal]

theorem baseline_normalized {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α) :
    ∑ x : Pattern α, baseline M Finset.univ x = 1 := by
  exact emission_normalized M M.pendant

theorem mixed_normalized {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) : ∑ x : Pattern α, mixed M σ Finset.univ x = 1 := by
  unfold mixed
  rw [← Finset.sum_div, Finset.sum_comm]
  norm_num [emission_normalized, Fintype.card_fun]

theorem singleton_normalized {α : Type} [Fintype α] (M : QuartetModel α) :
    ∑ x : Pattern α, singletonLikelihood M x = 1 := by
  unfold singletonLikelihood
  rw [← Fintype.prod_sum (fun (_ : Leaf) (y : α) => M.freq y)]
  simp [M.freq_sum]

end HeterotachyAlignment
