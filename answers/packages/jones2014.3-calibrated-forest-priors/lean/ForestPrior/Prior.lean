import ForestPrior.Graph
import ForestPrior.Fibers

namespace ForestPrior

universe u v

theorem bernoulli_nonnegative {E : Type u} [Fintype E] (p : E → ℝ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (a : E → Bool) :
    0 ≤ bernoulli p a := by
  classical
  apply Finset.prod_nonneg
  intro e _
  split_ifs
  · exact (hp e).1
  · exact sub_nonneg.mpr (hp e).2

theorem bernoulli_positive {E : Type u} [Fintype E] (p : E → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) (a : E → Bool) :
    0 < bernoulli p a := by
  classical
  apply Finset.prod_pos
  intro e _
  split_ifs
  · exact (hp e).1
  · exact sub_pos.mpr (hp e).2

open Classical

theorem bernoulli_normalized {E : Type u} [Fintype E] (p : E → ℝ) :
    ∑ a : E → Bool, bernoulli p a = 1 := by
  classical
  calc
    ∑ a : E → Bool, bernoulli p a =
        ∏ e, ∑ b : Bool, if b = true then p e else 1 - p e := by
      exact (Fintype.prod_sum (fun e (b : Bool) =>
        if b = true then p e else 1 - p e)).symm
    _ = 1 := by simp [Fintype.sum_bool]

theorem bernoulli_marginal {E : Type u} [Fintype E] (p : E → ℝ) (e : E) :
    ∑ a : E → Bool, (if a e = true then bernoulli p a else 0) = p e := by
  classical
  let g : E → Bool → ℝ := fun i b =>
    if i = e then (if b = true then p i else 0)
    else (if b = true then p i else 1 - p i)
  have hprod (a : E → Bool) :
      (∏ i, g i (a i)) = if a e = true then bernoulli p a else 0 := by
    by_cases he : a e = true
    · rw [if_pos he]
      unfold bernoulli
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = e
      · subst i
        simp [g, he]
      · simp [g, hi]
    · rw [if_neg he]
      apply Finset.prod_eq_zero (Finset.mem_univ e)
      simp [g, he]
  have hsum (i : E) : (∑ b : Bool, g i b) = if i = e then p e else 1 := by
    by_cases hi : i = e
    · subst i
      simp [g, Fintype.sum_bool]
    · simp [g, hi, Fintype.sum_bool]
  calc
    ∑ a : E → Bool, (if a e = true then bernoulli p a else 0) =
        ∑ a : E → Bool, ∏ i, g i (a i) := by
      apply Finset.sum_congr rfl
      intro a _
      exact (hprod a).symm
    _ = ∏ i, ∑ b : Bool, g i b := (Fintype.prod_sum g).symm
    _ = ∏ i, if i = e then p e else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      exact hsum i
    _ = p e := by simp

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]
  {left right : E → V}

/-- The complete joint edge-pattern law, including probabilities 0 and 1. -/
theorem forest_prior_pattern_law (hF : IsForest left right)
    (p : E → ℝ) (a : E → Bool) :
    ∑ P ∈ fiber (pattern left right) a, forestPrior left right p P =
      bernoulli p a := by
  exact corrected_fiber_mass (pattern left right) (bernoulli p) a
    (forest_realizes hF a)

theorem forest_prior_nonnegative (p : E → ℝ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (P : Partition V) :
    0 ≤ forestPrior left right p P :=
  corrected_nonnegative (pattern left right) (bernoulli p)
    (bernoulli_nonnegative p hp) P

theorem forest_prior_positive (p : E → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) (P : Partition V) :
    0 < forestPrior left right p P := by
  apply div_pos (bernoulli_positive p hp _)
  exact_mod_cast own_fiber_count_pos (pattern left right) P

theorem forest_prior_normalized (hF : IsForest left right) (p : E → ℝ) :
    ∑ P, forestPrior left right p P = 1 := by
  exact corrected_normalized (pattern left right) (bernoulli p)
    (forest_pattern_surjective hF) (bernoulli_normalized p)

/-- Every elicited same-species probability is retained exactly. -/
theorem forest_prior_marginal (hF : IsForest left right)
    (p : E → ℝ) (e : E) :
    equalityMarginal left right (forestPrior left right p) e = p e := by
  classical
  have hexpect := corrected_expectation (pattern left right) (bernoulli p)
    (fun a => if a e = true then 1 else 0) (forest_pattern_surjective hF)
  have hsimp :
      (∑ P, if pattern left right P e = true then forestPrior left right p P else 0) =
      ∑ a : E → Bool, if a e = true then bernoulli p a else 0 := by
    simpa only [mul_ite, mul_one, mul_zero, forestPrior] using hexpect
  exact hsimp.trans (bernoulli_marginal p e)

/-- Uniqueness among distributions that treat equally all completions of the
same elicited pattern.  No uniqueness is asserted without this condition. -/
theorem forest_prior_unique (p : E → ℝ) (q : Partition V → ℝ)
    (hconst : ∀ P Q, pattern left right P = pattern left right Q → q P = q Q)
    (hmass : ∀ a, ∑ P ∈ fiber (pattern left right) a, q P = bernoulli p a) :
    q = forestPrior left right p := by
  exact corrected_unique (pattern left right) (bernoulli p) q hconst hmass

/-- A finite probability law with deterministic edge marginals must contain
a partition realizing those deterministic decisions. -/
theorem deterministic_marginals_realizable (a : E → Bool)
    (q : Partition V → ℝ) (hq : ∀ P, 0 ≤ q P) (ht : ∑ P, q P = 1)
    (hm : ∀ e, equalityMarginal left right q e = if a e = true then 1 else 0) :
    ∃ P : Partition V, pattern left right P = a := by
  classical
  have hpos : ∃ P, 0 < q P := by
    by_contra h
    have hle : ∀ P, q P ≤ 0 := by
      intro P
      exact le_of_not_gt (fun hP => h ⟨P, hP⟩)
    have hs : (∑ P, q P) ≤ 0 := Finset.sum_nonpos (fun P _ => hle P)
    linarith
  obtain ⟨P, hP⟩ := hpos
  refine ⟨P, ?_⟩
  funext e
  have hcomp : equalityMarginal left right q e +
      (∑ Q, if pattern left right Q e = true then 0 else q Q) = 1 := by
    calc
      equalityMarginal left right q e +
          (∑ Q, if pattern left right Q e = true then 0 else q Q) = ∑ Q, q Q := by
        unfold equalityMarginal
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro Q _
        split_ifs <;> simp
      _ = 1 := ht
  cases ha : a e with
  | false =>
    have hzero : equalityMarginal left right q e = 0 := by
      simpa [ha] using hm e
    cases he : pattern left right P e with
    | false => rfl
    | true =>
      have hle : q P ≤ equalityMarginal left right q e := by
        unfold equalityMarginal
        have h := Finset.single_le_sum
          (s := (Finset.univ : Finset (Partition V)))
          (f := fun Q => if pattern left right Q e = true then q Q else 0)
          (fun Q _ => by
            split_ifs
            · exact hq Q
            · exact le_rfl) (Finset.mem_univ P)
        simpa [he] using h
      linarith
  | true =>
    have hone : equalityMarginal left right q e = 1 := by
      simpa [ha] using hm e
    have hzero : (∑ Q, if pattern left right Q e = true then 0 else q Q) = 0 := by
      linarith
    cases he : pattern left right P e with
    | true => rfl
    | false =>
      have hle : q P ≤ ∑ Q, if pattern left right Q e = true then 0 else q Q := by
        have h := Finset.single_le_sum
          (s := (Finset.univ : Finset (Partition V)))
          (f := fun Q => if pattern left right Q e = true then 0 else q Q)
          (fun Q _ => by
            split_ifs
            · exact le_rfl
            · exact hq Q) (Finset.mem_univ P)
        simpa [he] using h
      linarith

/-- Sharp elicitation-domain characterization for marginal probabilities,
not just for independently sampled indicator vectors. -/
theorem forest_iff_universal_marginals (left right : E → V) :
    IsForest left right ↔
      ∀ p : E → ℝ, (∀ e, 0 ≤ p e ∧ p e ≤ 1) →
        ∃ q : Partition V → ℝ, (∀ P, 0 ≤ q P) ∧
          (∑ P, q P = 1) ∧ ∀ e, equalityMarginal left right q e = p e := by
  classical
  constructor
  · intro hF p hp
    exact ⟨forestPrior left right p, forest_prior_nonnegative p hp,
      forest_prior_normalized hF p, forest_prior_marginal hF p⟩
  · intro h
    apply (universal_patterns_iff_forest left right).1
    intro a
    let p : E → ℝ := fun e => if a e = true then 1 else 0
    have hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1 := by
      intro e
      dsimp [p]
      split_ifs <;> norm_num
    obtain ⟨q, hq, ht, hm⟩ := h p hp
    exact deterministic_marginals_realizable a q hq ht hm

/-- Even one fully supported independent edge law is realizable exactly on
forests; on a cyclic graph an impossible binary pattern has positive mass. -/
theorem positive_product_law_iff_forest (left right : E → V) (p : E → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) :
    (∃ q : Partition V → ℝ,
      ∀ a, ∑ P ∈ fiber (pattern left right) a, q P = bernoulli p a) ↔
      IsForest left right := by
  classical
  constructor
  · rintro ⟨q, hq⟩ e hpath
    have hempty : fiber (pattern left right) (omitEdge e) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro P hP
      exact alternate_path_obstruction e hpath
        ⟨P, (mem_fiber (pattern left right) (omitEdge e) P).1 hP⟩
    have hmass := hq (omitEdge e)
    rw [hempty, Finset.sum_empty] at hmass
    have hpositive := bernoulli_positive p hp (omitEdge e)
    linarith
  · intro hF
    exact ⟨forestPrior left right p, forest_prior_pattern_law hF p⟩

end ForestPrior
