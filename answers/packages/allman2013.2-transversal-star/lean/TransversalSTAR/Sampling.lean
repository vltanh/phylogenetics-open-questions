module

public import TransversalSTAR.Projection

@[expose] public section
namespace TransversalSTAR

open scoped BigOperators

theorem fixed_restrictions {Ω U τ : Type*} [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    (p : Ω → ℝ) (q : U → ℝ) (r : Ω → U → τ) (P : τ → ℝ)
    (hq : ∑ u, q u = 1)
    (hfixed : ∀ u, q u ≠ 0 → ∀ t, (∑ ω, p ω * ind (r ω u = t)) = P t) :
    pushforward p (fun _ => q) r = P := by
  funext t
  unfold pushforward
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ u, q u * P t := by
      refine Finset.sum_congr rfl ?_
      intro u _
      by_cases hu : q u = 0
      · simp [hu]
      rw [← hfixed u hu t, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ = P t := by rw [← Finset.sum_mul, hq, one_mul]

theorem star_mean {σ α Ω τ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype τ] [DecidableEq τ]
    (p : Ω → ℝ) (T : Ω → Tree α) (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (r : Ω → (σ → α) → τ) (P : τ → ℝ) (d : τ → ℝ)
    (i j : σ) (hij : i ≠ j)
    (hfixed : ∀ u, jointWeight q u ≠ 0 → ∀ t, (∑ ω, p ω * ind (r ω u = t)) = P t)
    (hd : ∀ ω u, jointWeight q u ≠ 0 → d (r ω u) =
      2 * ((Fintype.card σ : ℝ) -
        Tree.optionDepth (u i) (u j) ((T ω).retain (selected u)))) :
    (∑ ω, p ω * projectedSTAR q (T ω) i j) = ∑ t, P t * d t := by
  have h := fixed_restrictions p (jointWeight q) r P (joint_mass q hq) hfixed
  rw [← mean_from_common_restriction_law p (fun _ => jointWeight q) r P h d]
  apply Finset.sum_congr rfl
  intro ω _
  rw [star_literal_average q hq (T ω) i j hij]
  unfold conditionalMean
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : jointWeight q u = 0
  · simp [hu]
  simp only [hd ω u hu]

/-- Independent two-stage draws induce the product of the one-locus laws. -/
theorem product_restrictions {J Ω U τ : Type*} [Fintype J] [DecidableEq J]
    [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    (p : J → Ω → ℝ) (q : J → Ω → U → ℝ) (r : J → Ω → U → τ) (P : J → τ → ℝ)
    (h : ∀ j, pushforward (p j) (q j) (r j) = P j) :
    pushforward (jointWeight p)
      (fun g => jointWeight (fun j => q j (g j)))
      (fun g u j => r j (g j) (u j)) = jointWeight P := by
  funext t
  unfold pushforward
  have aux (g : J → Ω) (u : J → U) :
      ind ((fun j => r j (g j) (u j)) = t) =
        ∏ j, ind (r j (g j) (u j) = t j) := by
    rw [prod_ind]
    exact congrArg ind (propext funext_iff)
  simp_rw [aux]
  have inner (g : J → Ω) := product_expectation (fun j => q j (g j))
    (fun j a => ind (r j (g j) a = t j))
  simp_rw [inner]
  rw [product_expectation p (fun j x => ∑ a, q j x a * ind (r j x a = t j))]
  apply Finset.prod_congr rfl
  intro j _
  exact congrFun (h j) (t j)

/-- A statistic may depend jointly on all loci, including through a topology rule. -/
theorem output_law {J Ω U τ : Type*} [Fintype J] [DecidableEq J]
    [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    (p : J → Ω → ℝ) (q : J → Ω → U → ℝ) (r : J → Ω → U → τ) (P : J → τ → ℝ)
    (h : ∀ j, pushforward (p j) (q j) (r j) = P j) (f : (J → τ) → ℝ) :
    (∑ g : J → Ω, jointWeight p g * ∑ u : J → U,
      jointWeight (fun j => q j (g j)) u * f (fun j => r j (g j) (u j))) =
      ∑ t, jointWeight P t * f t := by
  exact mean_from_common_restriction_law _ _ _ _ (product_restrictions p q r P h) f

end TransversalSTAR
