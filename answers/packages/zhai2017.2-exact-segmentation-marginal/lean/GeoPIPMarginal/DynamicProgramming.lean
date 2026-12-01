import GeoPIPMarginal.Resummation

namespace GeoPIPMarginal

open scoped BigOperators

/-- Add the first positive block to a composition of the remaining columns. -/
def joinFirst (n : ℕ) (p : Σ k : Fin (n + 1), Composition (n - k.val)) :
    Composition (n + 1) where
  blocks := (p.1.val + 1) :: p.2.blocks
  blocks_pos := by
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a; omega
    · exact p.2.blocks_pos h
  blocks_sum := by
    simp only [List.sum_cons, Composition.blocks_sum]
    have h := p.1.isLt
    omega

theorem joinFirst_injective (n : ℕ) : Function.Injective (joinFirst n) := by
  rintro ⟨k, c⟩ ⟨l, d⟩ h
  have hb := congrArg Composition.blocks h
  change (k.val + 1) :: c.blocks = (l.val + 1) :: d.blocks at hb
  have hk : k = l := Fin.ext (by have := (List.cons.inj hb).1; omega)
  subst l
  have hc : c = d := by
    apply Composition.ext
    exact (List.cons.inj hb).2
  subst d
  rfl

theorem joinFirst_surjective (n : ℕ) : Function.Surjective (joinFirst n) := by
  rintro ⟨xs, hp, hs⟩
  cases xs with
  | nil => simp at hs
  | cons a xs =>
    have ha : 0 < a := hp (by simp)
    have hsum : a + xs.sum = n + 1 := by simpa using hs
    let k : Fin (n + 1) := ⟨a - 1, by omega⟩
    let c : Composition (n - k.val) := {
      blocks := xs
      blocks_pos := by intro b hb; exact hp (by simp [hb])
      blocks_sum := by dsimp [k]; omega }
    refine ⟨⟨k, c⟩, ?_⟩
    apply Composition.ext
    change ((a - 1) + 1) :: xs = a :: xs
    congr 1
    omega

noncomputable def firstEquiv (n : ℕ) :
    (Σ k : Fin (n + 1), Composition (n - k.val)) ≃ Composition (n + 1) :=
  Equiv.ofBijective (joinFirst n) ⟨joinFirst_injective n, joinFirst_surjective n⟩

/-- The unique zero-column positive composition is the empty list. -/
theorem visibleSum_zero (b : ℕ → ℕ → ℝ) (t : ℝ) (i : ℕ) :
    visibleSum b t i 0 = 1 := by
  classical
  have hz (c : Composition 0) : c.blocks = [] := c.blocks_eq_nil.mpr rfl
  simp [visibleSum, Composition.length, hz, blockProduct, composition_card]

/-- Exact finite dynamic-programming recurrence, with no fixed length bound. -/
theorem visibleSum_succ (b : ℕ → ℕ → ℝ) (t : ℝ) (i n : ℕ) :
    visibleSum b t i (n + 1) =
      ∑ k : Fin (n + 1), t * b i (k.val + 1) *
        visibleSum b t (i + (k.val + 1)) (n - k.val) := by
  classical
  unfold visibleSum
  rw [← (firstEquiv n).sum_comp (fun c => t ^ c.length * blockProduct b i c.blocks)]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change t ^ (c.length + 1) *
    (b i (k.val + 1) * blockProduct b (i + (k.val + 1)) c.blocks) = _
  rw [pow_succ]
  ring

/-- The recurrence and its base condition uniquely determine all values. -/
theorem recurrence_unique (b : ℕ → ℕ → ℝ) (t : ℝ) (f : ℕ → ℕ → ℝ)
    (h0 : ∀ i, f i 0 = 1)
    (hs : ∀ i n, f i (n + 1) =
      ∑ k : Fin (n + 1), t * b i (k.val + 1) * f (i + (k.val + 1)) (n - k.val)) :
    ∀ i n, f i n = visibleSum b t i n := by
  intro i n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    cases n with
    | zero => rw [h0, visibleSum_zero]
    | succ n =>
      rw [hs, visibleSum_succ]
      apply Finset.sum_congr rfl
      intro k _
      rw [ih (n - k.val) (by omega)]

/-- The root likelihood uses an unweighted first positive block, avoiding division by 1-rho. -/
theorem marginal_dp (rho e : ℝ) (b : ℕ → ℕ → ℝ) (n : ℕ)
    (hr0 : 0 < rho) (hr1 : rho ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    marginal rho e b (n + 1) = rho * closure rho e ^ 2 *
      ∑ k : Fin (n + 1), b 0 (k.val + 1) *
        visibleSum b ((1 - rho) * closure rho e) (k.val + 1) (n - k.val) := by
  classical
  rw [marginal_nonempty rho e b (Nat.succ_pos n) hr0 hr1 he0 he1]
  rw [← (firstEquiv n).sum_comp (fun c =>
    rho * (1 - rho) ^ (c.length - 1) * closure rho e ^ (c.length + 1) *
      blockProduct b 0 c.blocks), Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold visibleSum
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change rho * (1 - rho) ^ ((c.length + 1) - 1) *
    closure rho e ^ ((c.length + 1) + 1) *
      (b 0 (k.val + 1) * blockProduct b (0 + (k.val + 1)) c.blocks) = _
  simp only [Nat.add_sub_cancel, zero_add, mul_pow]
  rw [show (c.length + 1) + 1 = c.length + 2 by omega, pow_add]
  ring

theorem visibleMoment_zero (b : ℕ → ℕ → ℝ) (t : ℝ) (i : ℕ) :
    visibleMoment b t i 0 = 0 := by
  classical
  have hz (c : Composition 0) : c.blocks = [] := c.blocks_eq_nil.mpr rfl
  simp [visibleMoment, Composition.length, hz]

/-- Propagating a first-moment accumulator costs only a constant factor. -/
theorem visibleMoment_succ (b : ℕ → ℕ → ℝ) (t : ℝ) (i n : ℕ) :
    visibleMoment b t i (n + 1) =
      ∑ k : Fin (n + 1), t * b i (k.val + 1) *
        (visibleSum b t (i + (k.val + 1)) (n - k.val) +
          visibleMoment b t (i + (k.val + 1)) (n - k.val)) := by
  classical
  unfold visibleMoment visibleSum
  rw [← (firstEquiv n).sum_comp (fun c =>
    (c.length : ℝ) * t ^ c.length * blockProduct b i c.blocks), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change ((c.length + 1 : ℕ) : ℝ) * t ^ (c.length + 1) *
    (b i (k.val + 1) * blockProduct b (i + (k.val + 1)) c.blocks) = _
  simp only [pow_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- The exact visible first moment has the same root extraction as the likelihood. -/
theorem visible_first_moment_dp (rho e : ℝ) (b : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ c : Composition (n + 1), (c.length : ℝ) *
      (rho * (1 - rho) ^ (c.length - 1) * closure rho e ^ (c.length + 1) *
        blockProduct b 0 c.blocks)) =
      rho * closure rho e ^ 2 * ∑ k : Fin (n + 1), b 0 (k.val + 1) *
        (visibleSum b ((1 - rho) * closure rho e) (k.val + 1) (n - k.val) +
          visibleMoment b ((1 - rho) * closure rho e) (k.val + 1) (n - k.val)) := by
  classical
  rw [← (firstEquiv n).sum_comp (fun c => (c.length : ℝ) *
    (rho * (1 - rho) ^ (c.length - 1) * closure rho e ^ (c.length + 1) *
      blockProduct b 0 c.blocks)), Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold visibleSum visibleMoment
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change ((c.length + 1 : ℕ) : ℝ) *
    (rho * (1 - rho) ^ ((c.length + 1) - 1) *
      closure rho e ^ ((c.length + 1) + 1) *
        (b 0 (k.val + 1) * blockProduct b (0 + (k.val + 1)) c.blocks)) = _
  simp only [Nat.add_sub_cancel, zero_add, mul_pow, Nat.cast_add, Nat.cast_one]
  rw [show (c.length + 1) + 1 = c.length + 2 by omega, pow_add]
  ring

/-- At rho=1 the original model has exactly one latent block, including the empty case. -/
theorem rho_one_nonempty (e : ℝ) (b : ℕ → ℕ → ℝ) (n : ℕ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    marginal 1 e b (n + 1) = b 0 (n + 1) := by
  classical
  have hz (i m : ℕ) : visibleSum b 0 i m = if m = 0 then 1 else 0 := by
    cases m with
    | zero => simp [visibleSum_zero]
    | succ m => simp [visibleSum_succ]
  rw [marginal_dp 1 e b n (by norm_num) le_rfl he0 he1]
  simp only [closure, sub_self, zero_mul, sub_zero, inv_one, one_pow,
    one_mul, hz]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro k _ hk
    have hlt : k.val < n := by
      have := k.isLt
      have hne : k.val ≠ n := fun h => hk (Fin.ext h)
      omega
    simp [show n - k.val ≠ 0 by omega]
  · simp

end GeoPIPMarginal
