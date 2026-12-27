module

public import VoteWeights.BernoulliBase
public import VoteWeights.CutsMask

public noncomputable section

namespace VoteWeights

open Finset Filter
open scoped Topology Classical

/-- When all potential crossing edges have the same probability, the cut
weight has the binomial law on those edges. -/
theorem chance_cut_binTail {m r : ℕ} (f : Fin m → Option (Fin r))
    (p : Link m → ℝ) (S A : Finset (Vert m)) (q t : ℝ)
    (h : ∀ e ∈ cutPool f S A, p e = q) :
    chance (pool f) p (fun G => (cutWeight G S A : ℝ) ≤ t) =
      binTail (cutPool f S A).card q t := by
  rw [← chance_binTail (pool f) p (cutPool f S A) q t (filter_subset _ _) h]
  unfold chance
  refine sum_congr (filter_congr ?_) (fun _ _ => rfl)
  intro G hG
  rw [cutWeight_eq_card (mem_powerset.mp hG)]

theorem chance_cut_internal {m r : ℕ} (f : Fin m → Option (Fin r)) (a b t : ℝ)
    {i : Fin 2} {A : Finset (Vert m)} (hA : A ⊆ block m i) :
    chance (pool f) (edgeProb m a b) (fun G => (cutWeight G (block m i) A : ℝ) ≤ t) =
      binTail (cutPool f (block m i) A).card (a * Real.log m / m) t := by
  exact chance_cut_binTail f _ _ _ _ _ (fun _ he => edgeProb_internal a b hA he)

theorem chance_cut_cross {m r : ℕ} (f : Fin m → Option (Fin r)) (a b t : ℝ) :
    chance (pool f) (edgeProb m a b) (fun G => (cutWeight G univ (block m 0) : ℝ) ≤ t) =
      binTail (crossPotential f) (b * Real.log m / (m : ℝ)^2) t := by
  rw [← card_cutPool_cross]
  exact chance_cut_binTail f _ _ _ _ _ (fun _ he => edgeProb_cross a b he)

/-- Sum over the possible vertex labels, bounding their multiplicities
by the block size. -/
theorem singleton_failure_bound {m r : ℕ} (f : Fin m → Option (Fin r))
    (a b t : ℝ) (hp : ∀ e ∈ pool f, edgeProb m a b e ∈ Set.Icc 0 1)
    (hq : a * Real.log m / m ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    chance (pool f) (edgeProb m a b)
      (fun G => ∃ x ∈ block m i, (cutWeight G (block m i) {x} : ℝ) ≤ t) ≤
    ∑ j : Option (Fin r), (m : ℝ) * binTail ((match j with
      | none => m
      | some v => (univ.filter fun x => f x = none).card +
          (univ.filter fun x => f x = some v).card) - 1) (a * Real.log m / m) t := by
  let n : Option (Fin r) → ℕ := fun j => (match j with
    | none => m
    | some v => (univ.filter fun x => f x = none).card +
        (univ.filter fun x => f x = some v).card) - 1
  let tail := fun j => binTail (n j) (a * Real.log m / m) t
  let ev := fun (x : Vert m) (G : Finset (Link m)) => (cutWeight G (block m i) {x} : ℝ) ≤ t
  refine (chance_union_le _ _ hp (block m i) ev).trans ?_
  calc
    _ ≤ ∑ _x ∈ block m i, ∑ j, tail j := by
      apply sum_le_sum
      intro x hx
      have hc : (cutPool f (block m i) {x}).card = n (f x.2) := by
        cases h : f x.2 with
        | none => exact card_cutPool_singleton_none f hx h
        | some j => exact card_cutPool_singleton_some f hx h
      unfold ev
      rw [chance_cut_internal f a b t (singleton_subset_iff.mpr hx), hc]
      exact single_le_sum (f := tail) (fun _ _ => binTail_nonneg _ _ _ hq) (mem_univ (f x.2))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_block, mul_sum]

theorem singleton_failure_limit {r : ℕ} (f : (m : ℕ) → Fin m → Option (Fin r))
    (a b : ℝ) (t : ℕ → ℝ)
    (hp : ∀ᶠ m in atTop, ∀ e ∈ pool (f m), edgeProb m a b e ∈ Set.Icc 0 1)
    (ha : 0 < a)
    (tail : ∀ j : Option (Fin r), Tendsto (fun m : ℕ => (m : ℝ) * binTail ((match j with
      | none => m
      | some v => (univ.filter fun x => f m x = none).card +
          (univ.filter fun x => f m x = some v).card) - 1)
        (a * Real.log m / m) (t m)) atTop (𝓝 0)) (i : Fin 2) :
    Tendsto (fun m => chance (pool (f m)) (edgeProb m a b)
      (fun G => ∃ x ∈ block m i, (cutWeight G (block m i) {x} : ℝ) ≤ t m)) atTop (𝓝 0) := by
  have hl : Tendsto (fun m : ℕ => Real.log m / (m : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hp' := hl.const_mul a
  rw [mul_zero] at hp'
  have hs := tendsto_finsetSum univ (fun j _ => tail j)
  rw [sum_const_zero] at hs
  refine squeeze_zero' ?_ ?_ hs
  · filter_upwards [hp] with m hm
    exact chance_nonneg _ _ hm _
  · filter_upwards [eventually_ge_atTop 1, hp, hp'.eventually_le_const zero_lt_one] with m hm h h'
    apply singleton_failure_bound (f m) a b (t m) h _ i
    rw [mul_div_assoc]
    exact ⟨mul_nonneg ha.le (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hm))
      (Nat.cast_nonneg _)), h'⟩

end VoteWeights
