import StochasticConsensus.Defs

namespace StochasticConsensus
open scoped BigOperators
noncomputable section

/-! A direct finite splitting proof replaces simultaneous diagonalization. -/

theorem joint_eigenvectors_complete
    {I V : Type*} [DecidableEq I] [AddCommGroup V] [Module ℝ V]
    (f : I → V →ₗ[ℝ] V)
    (hi : ∀ i v, f i (f i v) = f i v)
    (hc : ∀ i j v, f i (f j v) = f j (f i v))
    (s : Finset I) (g : V →ₗ[ℝ] V) :
    (∀ v, (∀ i ∈ s, f i v = 0 ∨ f i v = v) → g v = 0) → g = 0 := by
  induction s using Finset.induction_on with
  | empty =>
      intro h
      ext v
      exact h v (by simp)
  | @insert a s ha ih =>
      intro h
      apply ih
      intro v hv
      have h₁ : g (f a v) = 0 := by
        apply h
        intro i him
        rcases Finset.mem_insert.mp him with hia | him
        · subst i
          exact Or.inr (hi a v)
        · rcases hv i him with hz | he
          · left
            rw [hc i a v, hz, map_zero]
          · right
            rw [hc i a v, he]
      have h₂ : g (v - f a v) = 0 := by
        apply h
        intro i him
        rcases Finset.mem_insert.mp him with hia | him
        · subst i
          left
          rw [map_sub, hi a v, sub_self]
        · rcases hv i him with hz | he
          · left
            rw [map_sub, hz, hc i a v, hz, map_zero, sub_self]
          · right
            rw [map_sub, he, hc i a v, he]
      calc
        g v = g (f a v + (v - f a v)) := by congr 1; abel
        _ = g (f a v) + g (v - f a v) := map_add g _ _
        _ = 0 := by rw [h₁, h₂, add_zero]

theorem convex_boolean_extreme
    {I : Type*} [Fintype I] [DecidableEq I]
    (p b : I → ℝ) (c : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hb : ∀ i, b i = 0 ∨ b i = 1) (hc : c = 0 ∨ c = 1)
    (hm : ∑ i, p i * b i = c) (z : I) (hz : 0 < p z) : b z = c := by
  have zero_term : ∀ (q : I → ℝ),
      (∀ i, 0 ≤ q i) → (∑ i, q i = 0) → q z = 0 := by
    intro q hq hsum
    have hle : q z ≤ ∑ i, q i :=
      Finset.single_le_sum (fun i _ => hq i) (Finset.mem_univ z)
    linarith [hq z]
  have hb₀ : ∀ i, 0 ≤ b i := by
    intro i
    rcases hb i with h | h <;> rw [h] <;> norm_num
  have hb₁ : ∀ i, 0 ≤ 1 - b i := by
    intro i
    rcases hb i with h | h <;> rw [h] <;> norm_num
  rcases hc with rfl | rfl
  · have hzero := zero_term (fun i => p i * b i)
        (fun i => mul_nonneg (hp i) (hb₀ i)) hm
    exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hz)
  · have hsum : ∑ i, p i * (1 - b i) = 0 := by
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, hs, hm, sub_self]
    have hzero := zero_term (fun i => p i * (1 - b i))
        (fun i => mul_nonneg (hp i) (hb₁ i)) hsum
    have := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hz)
    linarith

theorem projection_mixture_support
    {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℝ V]
    (f : I → V →ₗ[ℝ] V)
    (hi : ∀ i v, f i (f i v) = f i v)
    (hc : ∀ i j v, f i (f j v) = f j (f i v))
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (x y : I) (hm : (f x).comp (f y) = ∑ i, p i • f i)
    (z : I) (hz : 0 < p z) : f z = (f x).comp (f y) := by
  classical
  apply sub_eq_zero.mp
  apply joint_eigenvectors_complete f hi hc Finset.univ
  intro v hv
  by_cases hv₀ : v = 0
  · simp [hv₀]
  let b : I → ℝ := fun i => if f i v = v then 1 else 0
  have hb : ∀ i, b i = 0 ∨ b i = 1 := by
    intro i
    by_cases h : f i v = v <;> simp [b, h]
  have he : ∀ i, f i v = b i • v := by
    intro i
    rcases hv i (Finset.mem_univ i) with h | h
    · have hne : f i v ≠ v := by rw [h]; exact Ne.symm hv₀
      simp [b, hne, h]
    · simp [b, h]
  have hxy : f x (f y v) = (b x * b y) • v := by
    rw [he y, map_smul, he x, smul_smul]
    congr 1
    ring
  have hsum : (∑ i, p i * b i) • v = (b x * b y) • v := by
    calc
      (∑ i, p i * b i) • v = ∑ i, p i • f i v := by
        simp_rw [he, smul_smul]
        exact Finset.sum_smul
      _ = (∑ i, p i • f i) v := by simp
      _ = f x (f y v) := by rw [← hm]; rfl
      _ = (b x * b y) • v := hxy
  have hcoef : ∑ i, p i * b i = b x * b y :=
    smul_left_injective ℝ hv₀ hsum
  have hprod : b x * b y = 0 ∨ b x * b y = 1 := by
    rcases hb x with hx | hx <;> rcases hb y with hy | hy <;> simp [hx, hy]
  have hzc := convex_boolean_extreme p b (b x * b y) hp hs hb hprod hcoef z hz
  simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  rw [he z, hxy, hzc, sub_self]

end
end StochasticConsensus
