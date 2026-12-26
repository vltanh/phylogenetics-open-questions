module

public import SplitRecall.Blocks
public import SplitRecall.Binary

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Real

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
variable {p q : A → ℝ} {K L : I → A → ℝ} {u v : I → ℝ} {pi : A → ℝ} {P : A → A → ℝ}


variable {t : ℝ}

theorem spin_square (x : Bool) : sign x ^ 2 = 1 := by cases x <;> norm_num [sign]

theorem spin_step (x : Bool) (t : ℝ) : avg (cfn t x) sign = t * sign x := by
  cases x <;> simp [avg,cfn,sign] <;> ring

noncomputable def totalSpin {h : ℕ} (y : Block Bool h) := ∑ a, sign (y a)

theorem halves_sum {h : ℕ} (y : Block Bool (h+1)) :
    totalSpin y = totalSpin (halves Bool h y).1 + totalSpin (halves Bool h y).2 := by
  let e : Fin (2^h) ⊕ Fin (2^h) ≃ Fin (2^(h+1)) :=
    finSumFinEquiv.trans (finCongr (by rw [pow_succ,mul_two]))
  unfold totalSpin
  rw [← e.sum_comp (fun a => sign (y a)),Fintype.sum_sum_type]
  rfl

theorem pair_moment {q : B → ℝ} (hp : validLaw p) (hq : validLaw q)
    (f : A → ℝ) (g : B → ℝ) :
    avg (pairLaw p q) (fun z => (f z.1 + g z.2)^2) =
      avg p (fun a => f a ^ 2) + avg q (fun b => g b ^ 2) + 2 * (avg p f * avg q g) := by
  have e (z : A × B) : (f z.1 + g z.2)^2 =
      (f z.1 ^ 2 * 1 + 1 * g z.2 ^ 2) + 2 * (f z.1 * g z.2) := by ring
  simp_rw [e]
  rw [avg_add,avg_add,avg_mul _ _ 2,avg_pair p q (fun a => f a ^ 2) (fun _ => 1),
    avg_pair p q (fun _ => 1) (fun b => g b ^ 2),avg_pair p q f g,
    avg_const hp,avg_const hq,one_mul,mul_one]

theorem pair_mean {q : B → ℝ} (hp : validLaw p) (hq : validLaw q)
    (f : A → ℝ) (g : B → ℝ) :
    avg (pairLaw p q) (fun z => f z.1 + g z.2) = avg p f + avg q g := by
  rw [avg_add]
  simpa only [mul_one,one_mul,avg_const hp,avg_const hq] using
    congrArg₂ (· + ·) (avg_pair p q f (fun _ => 1)) (avg_pair p q (fun _ => 1) g)

theorem block_mean (ht : 0 < t) (u : t < 1) (h : ℕ) (x : Bool) :
    avg (blockLaw (cfn t) h x) totalSpin = (2*t)^h * sign x := by
  induction h generalizing x with
  | zero => rw [block_zero]; simp [totalSpin]
  | succ h ih =>
    let q := step (cfn t) (blockLaw (cfn t) h) x
    have hv := step_valid (cfn_stationary ht u) (block_valid (cfn_stationary ht u) h) x
    have k : avg q totalSpin = (2*t)^h * (t * sign x) := by
      rw [show q = mix (cfn t x) (blockLaw (cfn t) h) from rfl,avg_mix]
      simp_rw [ih]
      rw [avg_mul,spin_step]
    rw [block_successor]
    have hh : (totalSpin (h := h+1)) =
        (fun z : Block Bool h × Block Bool h => totalSpin z.1 + totalSpin z.2) ∘ halves Bool h :=
      funext halves_sum
    rw [hh,avg_equiv,pair_mean hv hv totalSpin totalSpin,k,pow_succ]
    ring

noncomputable def varianceFactor (t : ℝ) (h : ℕ) :=
  1 + t^2 * ∑ i ∈ range h, (2*t^2)^i

theorem block_second (ht : 0 < t) (u : t < 1) (h : ℕ) (x : Bool) :
    avg (blockLaw (cfn t) h x) (fun z => totalSpin z ^ 2) =
      2^h * varianceFactor t h := by
  induction h generalizing x with
  | zero => rw [block_zero]; simp [totalSpin,varianceFactor,spin_square]
  | succ h ih =>
    have st := cfn_stationary ht u
    let q := step (cfn t) (blockLaw (cfn t) h) x
    have hv := step_valid st (block_valid st h) x
    have k : avg q totalSpin = (2*t)^h * (t * sign x) := by
      rw [show q = mix (cfn t x) (blockLaw (cfn t) h) from rfl,avg_mix]
      simp_rw [block_mean ht u]
      rw [avg_mul,spin_step]
    have m : avg q (fun z => totalSpin z ^ 2) = 2^h * varianceFactor t h := by
      rw [show q = mix (cfn t x) (blockLaw (cfn t) h) from rfl,avg_mix]
      simp_rw [ih]
      rw [avg_const (st.1 x)]
    rw [block_successor]
    have hh : (fun z : Block Bool (h+1) => totalSpin z ^ 2) =
        (fun z : Block Bool h × Block Bool h => (totalSpin z.1 + totalSpin z.2)^2)
          ∘ halves Bool h := funext fun z => congrArg (· ^ 2) (halves_sum z)
    rw [hh,avg_equiv,pair_moment hv hv totalSpin totalSpin,m,k,
      ← sq,mul_pow,mul_pow t,spin_square]
    unfold varianceFactor
    rw [sum_range_succ,pow_succ]
    ring

theorem factor_le (h : ℕ) (u : 2*t^2 < 1) :
    varianceFactor t h ≤ 1 + t^2 / (1-2*t^2) := by
  have pos : 0 < 1-2*t^2 := by linarith
  have geom := geom_sum_mul (2*t^2) h
  unfold varianceFactor
  refine add_le_add_right ?_ _
  apply (le_div_iff₀ pos).mpr
  have v : 0 ≤ t^2 * (2*t^2)^h := by positivity
  nlinarith [congrArg (fun a => t^2 * a) geom]

end SplitRecall
