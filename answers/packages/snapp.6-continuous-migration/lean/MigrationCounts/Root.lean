module

public import MigrationCounts.Limit

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

open Filter Topology

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {R : Rates D} {n : ℕ} (C : Clock R n)

theorem root_equation (x : Counts D) (hx : size x ≤ n) :
    step R C.rate (stationary R C.rate) x = stationary R C.rate x := by
  have ht := (tendsto_add_atTop_iff_nat 1).mpr (root_limit C x hx)
  apply tendsto_nhds_unique _ ht
  simp only [chain, Function.iterate_succ_apply', step]
  apply Tendsto.div_const
  apply Tendsto.add ((root_limit C x hx).const_mul _)
  apply tendsto_finsetSum
  intro i _
  rcases Nat.eq_zero_or_pos (x i) with hi | hi
  · simp only [hi, Nat.cast_zero, zero_mul]
    exact tendsto_const_nhds
  apply Tendsto.const_mul
  have hs := size_lose x i hi
  apply Tendsto.add ((root_limit C (lose x i) (by omega)).const_mul _)
  apply tendsto_finsetSum
  exact fun d _ => (root_limit C _ (by rwa [size_move x i d hi])).const_mul _

theorem root_generator (x : Counts D) (hx : size x ≤ n) :
    generator R (stationary R C.rate) x = 0 := by
  have h := root_equation C x hx
  rw [first_event, div_eq_iff C.positive.ne'] at h
  linarith

variable {v : D → ℝ} {ρ : ℝ}

theorem forget (h : Dissipates R v ρ) (hc : ρ ≤ C.rate)
    (f g : Payoff D) (hf : Boundary n f) (hg : Boundary n g)
    (k : ℕ) (x : Counts D) (hx : size x ≤ n) :
    |chain R C.rate k f x - chain R C.rate k g x| ≤
      (1 - ρ / C.rate) ^ k * potential v x := by
  induction k generalizing x with
  | zero =>
    change |f x - g x| ≤ _
    rw [pow_zero, one_mul]
    refine le_trans ?_ (potential_ge h.2.1 x)
    rcases Nat.eq_zero_or_pos (size x) with he | he
    · simp [hf.2 x he, hg.2 x he, he]
    have hp : (1 : ℝ) ≤ size x := by exact_mod_cast he
    exact abs_le.mpr ⟨by linarith [(hf.1 x hx).1, (hg.1 x hx).2],
      by linarith [(hf.1 x hx).2, (hg.1 x hx).1]⟩
  | succ k ih =>
    have hp := sub_nonneg.mpr ((div_le_one C.positive).mpr hc)
    have hb := step_dom C _ _ (fun y => (1 - ρ / C.rate) ^ k * potential v y) ih x hx
    rw [step_mul] at hb
    unfold chain
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ, mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_left (drift C v ρ h x) (pow_nonneg hp _))

theorem root_width (h : Dissipates R v ρ) (hc : ρ ≤ C.rate)
    (k : ℕ) (x : Counts D) (hx : size x ≤ n) :
    chain R C.rate k (fun _ => 1) x - chain R C.rate k terminal x ≤
      (1 - ρ / C.rate) ^ k * potential v x := by
  exact (le_abs_self _).trans (forget C h hc (fun _ => 1) terminal
    ⟨fun _ _ => ⟨zero_le_one,le_rfl⟩,fun _ _ => rfl⟩ (boundary_terminal D n) k x hx)

theorem root_convergence (h : Dissipates R v ρ) (hc : ρ ≤ C.rate)
    (f : Payoff D) (hf : Boundary n f) (x : Counts D) (hx : size x ≤ n) :
    Tendsto (fun k => chain R C.rate k f x) atTop (𝓝 (stationary R C.rate x)) := by
  have hp := sub_nonneg.mpr ((div_le_one C.positive).mpr hc)
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one hp
    (sub_lt_self _ (div_pos h.1 C.positive))).mul_const (potential v x)
  rw [zero_mul] at hz
  have hh : Tendsto (fun k => chain R C.rate k f x - chain R C.rate k terminal x)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) hz
    rw [Real.norm_eq_abs]
    exact forget C h hc f terminal hf (boundary_terminal D n) k x hx
  simpa using hh.add (root_limit C x hx)

theorem root_unique (h : Dissipates R v ρ) (hc : ρ ≤ C.rate)
    (f : Payoff D) (hf : Boundary n f) (hg : ∀ x, size x ≤ n → generator R f x = 0)
    (x : Counts D) (hx : size x ≤ n) : f x = stationary R C.rate x := by
  have eq : ∀ k, chain R C.rate k f x = f x := by
    intro k
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      have he := step_dom C (chain R C.rate k f) f (fun _ => 0)
        (fun y hy => by simp [ih y hy]) x hx
      have he' := he.trans (step_const C 0 le_rfl x)
      rw [abs_nonpos_iff, sub_eq_zero] at he'
      unfold chain at *
      rw [Function.iterate_succ_apply', he', first_event, hg x hx,
        add_zero, mul_div_cancel_left₀ _ C.positive.ne']
  apply tendsto_nhds_unique _ (root_convergence C h hc f hf x hx)
  simp only [eq]
  exact tendsto_const_nhds

end MigrationCounts
