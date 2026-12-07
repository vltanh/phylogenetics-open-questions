import ContinuousLikelihood.Inequalities

open scoped BigOperators
open Finset ContinuousLikelihood

namespace ContinuousLikelihoodSolution

private theorem likelihood_nonneg {Ω : Type*} [Fintype Ω] {k : ℕ}
    (p : Law Ω) (hp : ProbabilityLaw p) (x : Fin k → Ω) : 0 ≤ likelihood p x :=
  prod_nonneg fun _ _ => hp.1 _

private theorem likelihood_envelope {Ω : Type*} [Fintype Ω] {k : ℕ} (q u : Law Ω)
    (hq : ProbabilityLaw q) (c : ℝ) (dom : ∀ x, q x ≤ Real.exp c * u x) (x : Fin k → Ω) :
    likelihood q x ≤ Real.exp ((k : ℝ) * c) * likelihood u x := by
  unfold likelihood
  rw [Real.exp_natCast_mul]
  have constant : (∏ _ : Fin k, Real.exp c) = Real.exp c ^ k := by simp
  rw [← constant, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => hq.1 (x i)) (fun i _ => dom (x i))

private theorem root_likelihood_sum {Ω : Type*} [Fintype Ω] {k : ℕ} (p q : Law Ω)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) :
    (∑ x : Fin k → Ω, Real.sqrt (likelihood p x * likelihood q x)) = affinity p q ^ k := by
  classical
  unfold likelihood affinity
  simp_rw [← prod_mul_distrib, Real.sqrt_prod univ (fun i _ => mul_nonneg (hp.1 _) (hq.1 _))]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (j : Ω) => Real.sqrt (p j * q j))]
  simp

private theorem mass_point_bound {Ω : Type*} [Fintype Ω] {k : ℕ}
    (p u : Law Ω) (hp : ProbabilityLaw p) (hu : ProbabilityLaw u) (x : Fin k → Ω)
    (s : ℝ) (comp : likelihood p x ≤ Real.exp (2 * s) * likelihood u x) :
    likelihood p x ≤ Real.exp s * Real.sqrt (likelihood p x * likelihood u x) := by
  have pn := likelihood_nonneg p hp x
  have un := likelihood_nonneg u hu x
  apply (sq_le_sq₀ pn (mul_nonneg (Real.exp_pos s).le (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg pn un), ← Real.exp_natCast_mul]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right comp pn]

private theorem finite_likelihood_bound {Ω : Type*} [Fintype Ω] {k : ℕ}
    (p : Law Ω) (events : Set (Fin k → Ω)) (grid : Finset (Law Ω))
    (δ slack : ℝ) (hp : ProbabilityLaw p) (hδ : 0 ≤ δ)
    (hgrid : ∀ q ∈ grid, ProbabilityLaw q ∧ δ ≤ tv p q)
    (witness : ∀ x ∈ events, ∃ u ∈ grid,
      likelihood p x ≤ Real.exp ((k : ℝ) * slack) * likelihood u x)
    (hpenalty : slack ≤ δ ^ 2 / 2) :
    independentMass (k := k) p events ≤
      (grid.card : ℝ) * Real.exp (-(k : ℝ) * δ ^ 2 / 4) := by
  classical
  let s := (k : ℝ) * slack / 2
  let term (x : Fin k → Ω) (q : Law Ω) := Real.exp s * Real.sqrt (likelihood p x * likelihood q x)
  have term_nn (x : Fin k → Ω) (q : Law Ω) : 0 ≤ term x q :=
    mul_nonneg (Real.exp_pos s).le (Real.sqrt_nonneg _)
  have point (x : Fin k → Ω) :
      (if x ∈ events then likelihood p x else 0) ≤ ∑ q ∈ grid, term x q := by
    split_ifs with hx
    · obtain ⟨u, ug, cover⟩ := witness x hx
      have alt : likelihood p x ≤ Real.exp (2 * s) * likelihood u x := by
        rw [show 2 * s = (k : ℝ) * slack by dsimp [s]; ring]
        exact cover
      exact (mass_point_bound p u hp (hgrid u ug).1 x s alt).trans
        (single_le_sum (fun v _ => term_nn x v) ug)
    · exact sum_nonneg fun v _ => term_nn x v
  have term_total (q : Law Ω) (qg : q ∈ grid) : ∑ x, term x q ≤ Real.exp (-(k : ℝ) * δ ^ 2 / 4) := by
    have qlaw := (hgrid q qg).1
    have qsep := (hgrid q qg).2
    have tvsquare : δ ^ 2 ≤ tv p q ^ 2 := (sq_le_sq₀ hδ (hδ.trans qsep)).mpr qsep
    have aa : affinity p q ≤ Real.exp (-δ ^ 2 / 2) :=
      (affinity_upper_bound p q hp qlaw).trans (Real.exp_le_exp.mpr (by linarith))
    have ann : 0 ≤ affinity p q := sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have pow := pow_le_pow_left₀ ann aa k
    simp only [← Real.exp_natCast_mul] at pow
    have exponents : s + (k : ℝ) * (-δ ^ 2 / 2) ≤ -(k : ℝ) * δ ^ 2 / 4 := by
      dsimp [s]
      nlinarith [mul_le_mul_of_nonneg_left hpenalty (Nat.cast_nonneg (α := ℝ) k)]
    calc
      _ = Real.exp s * affinity p q ^ k := by
        unfold term
        rw [← mul_sum, root_likelihood_sum p q hp qlaw]
      _ ≤ Real.exp s * Real.exp ((k : ℝ) * (-δ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left pow (Real.exp_pos s).le
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr exponents
  unfold independentMass
  rw [sum_filter]
  calc
    _ ≤ ∑ x, ∑ q ∈ grid, term x q := sum_le_sum fun x _ => point x
    _ = ∑ q ∈ grid, ∑ x, term x q := sum_comm
    _ ≤ ∑ _q ∈ grid, Real.exp (-(k : ℝ) * δ ^ 2 / 4) := sum_le_sum term_total
    _ = _ := by simp [nsmul_eq_mul]

private theorem rescale_threshold {Ω : Type*} {k : ℕ}
    (p u : Law Ω) (x : Fin k → Ω) (b c : ℝ)
    (bound : Real.exp (-(k : ℝ) * b) * likelihood p x ≤
      Real.exp ((k : ℝ) * c) * likelihood u x) :
    likelihood p x ≤ Real.exp ((k : ℝ) * (b + c)) * likelihood u x := by
  calc
    _ = Real.exp ((k : ℝ) * b) * (Real.exp (-(k : ℝ) * b) * likelihood p x) := by
      rw [← mul_assoc, ← Real.exp_add, show (k : ℝ) * b + -(k : ℝ) * b = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp ((k : ℝ) * b) * (Real.exp ((k : ℝ) * c) * likelihood u x) :=
      mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, mul_add]

/-- A finite envelope of separated probability laws bounds the competitive likelihood event. -/
theorem continuous_likelihood_union_bound {Ω : Type*} [Fintype Ω] {k : ℕ}
    (p : Law Ω) (wrong : Set (Law Ω)) (grid : Finset (Law Ω))
    (δ b c : ℝ) (hp : ProbabilityLaw p) (hδ : 0 ≤ δ)
    (hwrong : ∀ q ∈ wrong, ProbabilityLaw q)
    (hgrid : ∀ q ∈ grid, ProbabilityLaw q ∧ δ ≤ tv p q)
    (hcover : Envelope c wrong grid) (hpenalty : b + c ≤ δ ^ 2 / 2) :
    independentMass (k := k) p (Competitive p wrong b) ≤
      (grid.card : ℝ) * Real.exp (-(k : ℝ) * δ ^ 2 / 4) := by
  refine finite_likelihood_bound p _ grid δ (b + c) hp hδ hgrid ?_ hpenalty
  intro x hx
  obtain ⟨q, hq, competitive⟩ := hx
  obtain ⟨u, ug, dom⟩ := hcover q hq
  have env := likelihood_envelope q u (hwrong q hq) c dom x
  exact ⟨u, ug, rescale_threshold p u x b c (competitive.trans env)⟩

/-- The same probability bound applies to a likelihood supremum, including an unattained one. -/
theorem continuous_likelihood_supremum_union_bound {Ω : Type*} [Fintype Ω] {k : ℕ}
    (p : Law Ω) (wrong : Set (Law Ω)) (grid : Finset (Law Ω))
    (δ b c : ℝ) (hp : ProbabilityLaw p) (hδ : 0 ≤ δ)
    (hwrong : ∀ q ∈ wrong, ProbabilityLaw q)
    (hgrid : ∀ q ∈ grid, ProbabilityLaw q ∧ δ ≤ tv p q)
    (hcover : Envelope c wrong grid) (hpenalty : b + c ≤ δ ^ 2 / 2) :
    independentMass (k := k) p (CompetitiveSup p wrong b) ≤
      (grid.card : ℝ) * Real.exp (-(k : ℝ) * δ ^ 2 / 4) := by
  classical
  refine finite_likelihood_bound p _ grid δ (b + c) hp hδ hgrid ?_ hpenalty
  intro x hx
  obtain ⟨ne, competitive⟩ := hx
  letI : Nonempty wrong := ne.to_subtype
  have grid_ne : grid.Nonempty := by
    obtain ⟨q, hq⟩ := ne
    obtain ⟨u, ug, _⟩ := hcover q hq
    exact ⟨u, ug⟩
  obtain ⟨best, bg, largest⟩ := exists_max_image grid (fun u => likelihood u x) grid_ne
  have upper : sSup (Set.range fun q : wrong => likelihood q.1 x) ≤
      Real.exp ((k : ℝ) * c) * likelihood best x := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨q,rfl⟩
    obtain ⟨u, ug, dom⟩ := hcover q.1 q.2
    exact (likelihood_envelope q.1 u (hwrong q.1 q.2) c dom x).trans
      (mul_le_mul_of_nonneg_left (largest u ug) (Real.exp_pos _).le)
  exact ⟨best, bg, rescale_threshold p best x b c (competitive.trans upper)⟩

end ContinuousLikelihoodSolution
