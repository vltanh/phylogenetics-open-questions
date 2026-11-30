import CriticalHeight.BlockMoments

noncomputable section
open scoped BigOperators Classical

namespace CriticalHeight

theorem tensor_average_moments {I : Type*} [Fintype I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, Law (Ω i)) (f : ∀ i, Ω i → ℝ) (m : I → ℝ)
    (B L C : ℝ) (hB : 0 < B) (hL : 0 < L) (hcard : (Fintype.card I : ℝ) = B)
    (hm : ∀ i, mean (p i) (f i) = m i)
    (hv : ∀ i, moment2 (p i) (f i) (m i) ≤ C * L ^ 2) :
    mean (Law.tensor p) (fun z => (∑ i, f i (z i)) / (B * L)) =
      (∑ i, m i) / (B * L) ∧
    moment2 (Law.tensor p) (fun z => (∑ i, f i (z i)) / (B * L))
      ((∑ i, m i) / (B * L)) ≤ C / B := by
  constructor
  · rw [mean_div_const, mean_fin_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (mean_tensor_coordinate p f i).trans (hm i)
  · apply average_moment_bound (Law.tensor p) (fun i z => f i (z i)) m B L C hB hL hcard
    · exact tensor_centered_cross_zero p f m hm
    · intro i
      have ht := mean_tensor_coordinate p (fun j x => (f j x - m j) ^ 2) i
      change mean (Law.tensor p) (fun z => (f i (z i) - m i) ^ 2) ≤ C * L ^ 2
      rw [ht]
      exact hv i

theorem markov_block_product_bound {α : Type*} [Fintype α]
    (π : Law α) (left right : α → Law α) (w : α → ℝ) (qa qb κ C L : ℝ)
    (hstationaryA : ∀ b, (∑ a, π.weight a * (left a).weight b) = π.weight b)
    (hstationaryB : ∀ b, (∑ a, π.weight a * (right a).weight b) = π.weight b)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (hfourth : mean π (fun a => w a ^ 4) = κ)
    (paired : List Bool) (hlen : (paired.length : ℝ) = L)
    (hL : 1 ≤ L) (hκ : κ ≤ C) (hC : 3 ≤ C) :
    mean (blockLaw (siteLaw π left right) paired) (blockProduct w paired) =
      (qa * qb) * sharedCount paired ∧
    moment2 (blockLaw (siteLaw π left right) paired) (blockProduct w paired)
      ((qa * qb) * sharedCount paired) ≤ C * L ^ 2 := by
  obtain ⟨_, _, _, _, hl4, hr4, hcross⟩ := markov_block_moments
    π left right w qa qb κ hstationaryA hstationaryB heigenA heigenB hmean hsecond hfourth paired
  refine ⟨hcross, ?_⟩
  have hlbound : mean (blockLaw (siteLaw π left right) paired)
      (fun z => blockSum (pairLeft w) paired.length z ^ 4) ≤ C * L ^ 2 := by
    rw [hl4, hlen]
    exact fourth_moment_bound L κ C hL hκ hC
  have hrbound : mean (blockLaw (siteLaw π left right) paired)
      (fun z => blockSum (pairRight w) paired.length z ^ 4) ≤ C * L ^ 2 := by
    rw [hr4, hlen]
    exact fourth_moment_bound L κ C hL hκ hC
  have hv := block_product_variance (blockLaw (siteLaw π left right) paired)
    (blockSum (pairLeft w) paired.length) (blockSum (pairRight w) paired.length) C L hlbound hrbound
  unfold variance at hv
  rw [hcross] at hv
  exact hv

/-- The conditional mean and variance of the actual retained-block estimator,
derived from kernels, site draws and independent blocks rather than assumed. -/
theorem retained_estimator_moments {α I : Type*} [Fintype α] [Fintype I]
    (π : Law α) (left right : α → Law α) (w : α → ℝ) (qa qb κ C B L : ℝ)
    (hstationaryA : ∀ b, (∑ a, π.weight a * (left a).weight b) = π.weight b)
    (hstationaryB : ∀ b, (∑ a, π.weight a * (right a).weight b) = π.weight b)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (hfourth : mean π (fun a => w a ^ 4) = κ)
    (paired : I → List Bool) (hlen : ∀ i, ((paired i).length : ℝ) = L)
    (hB : 0 < B) (hcard : (Fintype.card I : ℝ) = B)
    (hL : 1 ≤ L) (hκ : κ ≤ C) (hC : 3 ≤ C) :
    mean (retainedLaw π left right paired) (retainedEstimate w paired B L) =
      retainedCenter paired (qa * qb) B L ∧
    moment2 (retainedLaw π left right paired) (retainedEstimate w paired B L)
      (retainedCenter paired (qa * qb) B L) ≤ C / B := by
  have hlocal := fun i => markov_block_product_bound π left right w qa qb κ C L
    hstationaryA hstationaryB heigenA heigenB hmean hsecond hfourth
    (paired i) (hlen i) hL hκ hC
  exact tensor_average_moments
    (fun i => blockLaw (siteLaw π left right) (paired i))
    (fun i => blockProduct w (paired i))
    (fun i => (qa * qb) * sharedCount (paired i)) B L C hB (by linarith) hcard
    (fun i => (hlocal i).1) (fun i => (hlocal i).2)

theorem forget_ancestor_block_sums {α : Type*} (w : α → ℝ) (n : ℕ)
    (z : TensorSpace (α × (α × α)) n) :
    blockSum (fun x : α × α => w x.1) n (forgetAncestorBlock n z) =
        blockSum (pairLeft w) n z ∧
    blockSum (fun x : α × α => w x.2) n (forgetAncestorBlock n z) =
        blockSum (pairRight w) n z := by
  induction n generalizing z with
  | zero => simp [blockSum]
  | succ n ih =>
      obtain ⟨hl, hr⟩ := ih z.2
      simp only [forgetAncestorBlock, blockSum, pairLeft, pairRight]
      exact ⟨congrArg (fun t => w z.1.2.1 + t) hl,
        congrArg (fun t => w z.1.2.2 + t) hr⟩

theorem retained_estimate_forget {α I : Type*} [Fintype I]
    (w : α → ℝ) (paired : I → List Bool) (B L : ℝ)
    (z : ∀ i, TensorSpace (α × (α × α)) (paired i).length) :
    retainedObservedEstimate w paired B L
      (fun i => forgetAncestorBlock (paired i).length (z i)) =
        retainedEstimate w paired B L z := by
  unfold retainedObservedEstimate retainedEstimate
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hl, hr⟩ := forget_ancestor_block_sums w (paired i).length (z i)
  exact congrArg₂ (fun a b : ℝ => a * b) hl hr

/-- Only observed tip letters occur in the pushforward law and its estimator;
artificial ancestral marks are integrated out. -/
theorem retained_observed_moments {α I : Type*} [Fintype α] [Fintype I]
    (π : Law α) (left right : α → Law α) (w : α → ℝ) (qa qb κ C B L : ℝ)
    (hstationaryA : ∀ b, (∑ a, π.weight a * (left a).weight b) = π.weight b)
    (hstationaryB : ∀ b, (∑ a, π.weight a * (right a).weight b) = π.weight b)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (hfourth : mean π (fun a => w a ^ 4) = κ)
    (paired : I → List Bool) (hlen : ∀ i, ((paired i).length : ℝ) = L)
    (hB : 0 < B) (hcard : (Fintype.card I : ℝ) = B)
    (hL : 1 ≤ L) (hκ : κ ≤ C) (hC : 3 ≤ C) :
    mean (retainedObservedLaw π left right paired) (retainedObservedEstimate w paired B L) =
      retainedCenter paired (qa * qb) B L ∧
    moment2 (retainedObservedLaw π left right paired) (retainedObservedEstimate w paired B L)
      (retainedCenter paired (qa * qb) B L) ≤ C / B := by
  have hm := retained_estimator_moments π left right w qa qb κ C B L
    hstationaryA hstationaryB heigenA heigenB hmean hsecond hfourth
    paired hlen hB hcard hL hκ hC
  constructor
  · unfold retainedObservedLaw
    rw [mean_map]
    simp_rw [retained_estimate_forget]
    exact hm.1
  · unfold moment2 retainedObservedLaw
    rw [mean_map]
    simp_rw [retained_estimate_forget]
    exact hm.2

end CriticalHeight
