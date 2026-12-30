module

public import LocusQuartets.KingmanBoundedCount
public import LocusQuartets.RootModel

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman.Bounded

open scoped NNReal
open Root (Split)

variable {m n : ℕ}

/-- Number the marks x, y, z, w by 0, 1, 2, 3. The first merger of two
marked lineages resolves the triple or quartet. -/
def resolves (p : Pair m) : Split :=
  if p.1.val / 2 = p.2.val / 2 then .xy
  else if p.1.val % 2 = p.2.val % 2 then .xz else .xw

def reward (u : Split) (p : Pair m) : ℝ :=
  (if resolves p = .xy then 1 else 0) - (if resolves p = u then 1 else 0)

private theorem reward_sum (u : Split) (m : ℕ) :
    (∑ p ∈ pairs m, reward u p) =
      ((∑ p ∈ pairs m, ((if resolves p = .xy then (1:ℤ) else 0) -
        (if resolves p = u then 1 else 0))) : ℤ) := by
  simp [reward]

/-- Before any population contains three focal species, a focal merger
selects a pair belonging to the true split. -/
theorem early_mean {u : Split} (hu : u ≠ .xy) : pairMean (reward (m := 2) u) = 1 := by
  rw [pairMean, reward_sum]
  have h : (∑ p ∈ pairs 2, ((if resolves p = .xy then (1:ℤ) else 0) -
      (if resolves p = u then 1 else 0))) = 2 := by
    cases u <;> first | contradiction | decide
  rw [h,pairs_card]
  norm_num

/-- With three or four focal species present, the first marked pair gives
each resolution the same total mass. -/
theorem late_mean (u : Split) (hm : m = 3 ∨ m = 4) :
    pairMean (reward (m := m) u) = 0 := by
  rw [pairMean, reward_sum]
  have h : (∑ p ∈ pairs m, ((if resolves p = .xy then (1:ℤ) else 0) -
      (if resolves p = u then 1 else 0))) = 0 := by
    rcases hm with rfl|rfl <;> cases u <;> decide
  rw [h, Int.cast_zero, zero_div]

/-- `full` tests coalescence of the entire population by the deadline.
`score` tests the contrast times the same indicator, starting before any
merger of two marks. After such a merger, only the count test remains. -/
structure Value where
  full : Test
  score : Test

def Value.residual (V : Value) := V.full - V.score

variable (N : Capacity) (y : Pair m → ℝ)

def pairTick (V : Value) : Value where
  full := tick N V.full
  score n := pairMean y * (tick N V.full n - avoid N m V.full n) + avoid N m V.score n

private theorem mean_const (hn : 2 ≤ n) (c : ℝ) : pairMean (fun _ : Pair n => c) = c := by
  rw [pairMean, Finset.sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (pairs_pos hn).ne']

private theorem mean_mul (c : ℝ) : pairMean (fun p => y p * c) = pairMean y * c := by
  rw [pairMean, ← Finset.sum_mul, pairMean,div_mul_eq_mul_div]

/-- Choose a uniform ordered slot pair. Inactive pairs leave the population
unchanged, while a merger of any two live lineages decreases its size. -/
theorem full_tick (e : Fin n ↪ Fin N.val) (hn : 2 ≤ n) (f : Test) :
    tick N f n =
      pairMean (onPair e (fun _ => f (n-1)) (fun _ => f n)) := by
  have h : n ≤ N.val := by simpa using Fintype.card_le_of_embedding e
  rw [pair_thinning e hn,mean_const hn,tick,active_eq h]

/-- An explicit uniform tick, for arbitrary placements of the live and
marked lineages. The continuation attached to each focal merger tests
completion of all remaining lineages, including the unmarked ones. -/
theorem marked_tick (e : Fin n ↪ Fin N.val) (v : Fin m ↪ Fin n)
    (hm : 2 ≤ m) (V : Value) :
    (pairTick N y V).score n = pairMean (onPair e
      (onPair v (fun p => y p * V.full (n-1)) (fun _ => V.score (n-1)))
      (fun _ => V.score n)) := by
  have hn : m ≤ n := by simpa using Fintype.card_le_of_embedding v
  have hN : n ≤ N.val := by simpa using Fintype.card_le_of_embedding e
  have he : visibleFraction N.val n * visibleFraction n m = visibleFraction N.val m := by
    unfold visibleFraction
    have := (pairs_pos (hm.trans hn)).ne'
    have := (pairs_pos N.property).ne'
    field_simp
  rw [pair_thinning e (hm.trans hn), pair_thinning v hm, mean_mul]
  simp only [pairTick,tick,avoid,hidden_eq N hn, active_eq hN,active_eq (hn.trans hN)]
  rw [← he]
  ring

theorem pairTick_full (V : Value) (k : ℕ) :
    ((pairTick N y)^[k] V).full = (tick N)^[k] V.full := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',pairTick]
    exact congrArg (tick N) ih

theorem pairTick_fair (V : Value) (hy : pairMean y = 0) (hv : V.score = 0) (k : ℕ) :
    ((pairTick N y)^[k] V).score = 0 := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    funext n
    simp [pairTick,hy,ih,avoid]

theorem pairTick_early (V : Value) (hy : pairMean y = 1) (k : ℕ) :
    ((pairTick N y)^[k] V).residual = (avoid N m)^[k] V.residual := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',← ih]
    funext n
    simp only [Value.residual,pairTick,hy,Pi.sub_apply,avoid]
    ring

def interval (t : ℝ≥0) (V : Value) : Value where
  full := evolve N t V.full
  score n := average N t fun k => ((pairTick N y)^[k] V).score n

theorem interval_fair (t : ℝ≥0) (V : Value) (hy : pairMean y = 0) (hv : V.score = 0) :
    (interval N y t V).score = 0 := by
  funext n
  simp [interval,pairTick_fair N y V hy hv,average_const]

theorem interval_early (t : ℝ≥0) (V : Value) (hy : pairMean y = 1)
    (hf : Probability V.full) (hr : Probability V.residual) :
    (interval N y t V).residual = untouched N t m V.residual := by
  funext n
  have h₁ := average_sum N t (fun k => ticks_bounds N k hf n)
  have h₂ := average_sum N t (fun k => avoids_bounds N m k hr n)
  have hs : HasSum (fun k => weight N t k * ((pairTick N y)^[k] V).score n)
      (evolve N t V.full n - untouched N t m V.residual n) := by
    refine (h₁.sub h₂).congr_fun fun k => ?_
    rw [← pairTick_full N y V, ← pairTick_early N y V hy, Value.residual, Pi.sub_apply]
    ring
  simp only [Value.residual,Pi.sub_apply,interval,average,hs.tsum_eq]
  exact sub_sub_cancel _ _

end LocusQuartets.Kingman.Bounded
