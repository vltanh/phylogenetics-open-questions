module

public import MigrationCounts.Drift

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

open Filter Topology

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {R : Rates D} {n : ℕ} (C : Clock R n)

omit [DecidableEq D] in
theorem boundary_terminal (D : Type*) [Fintype D] (n : ℕ) :
    Boundary n (terminal (D := D)) := by
  refine ⟨?_, fun x hx => by simp [terminal, hx]⟩
  intro x _
  unfold terminal
  split <;> norm_num

theorem chain_mono (f g : Payoff D) (h : ∀ x, size x ≤ n → f x ≤ g x)
    (k : ℕ) (x : Counts D) (hx : size x ≤ n) :
    chain R C.rate k f x ≤ chain R C.rate k g x := by
  induction k generalizing x with
  | zero => exact h x hx
  | succ k ih =>
    unfold chain
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step_mono C _ _ ih x hx

theorem chain_boundary (f : Payoff D) (h : Boundary n f) (k : ℕ) :
    Boundary n (chain R C.rate k f) := by
  refine ⟨chain_range C f h.1 k, ?_⟩
  intro x hx
  induction k with
  | zero => exact h.2 x hx
  | succ k ih =>
    unfold chain
    rw [Function.iterate_succ_apply', step_empty C _ x hx]
    exact ih

theorem terminal_mono (x : Counts D) (hx : size x ≤ n) :
    Monotone (fun k => chain R C.rate k terminal x) := by
  apply monotone_nat_of_le_succ
  intro k
  change chain _ _ _ _ _ ≤ chain _ _ (k+1) _ _
  rw [show chain R C.rate (k+1) terminal = chain R C.rate k (step R C.rate terminal)
    from Function.iterate_succ_apply _ _ _]
  apply chain_mono C _ _ _ k x hx
  intro y hy
  by_cases he : size y = 0
  · rw [step_empty C _ y he]
  · have hr := (step_range C _ (boundary_terminal D n).1 y hy).1
    simpa [terminal, he] using hr

theorem root_limit (x : Counts D) (hx : size x ≤ n) :
    Tendsto (fun k => chain R C.rate k terminal x) atTop (𝓝 (stationary R C.rate x)) := by
  have hb : BddAbove (Set.range (fun k => chain R C.rate k terminal x)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k,rfl⟩
    exact (chain_range C _ (boundary_terminal D n).1 k x hx).2
  have hl := tendsto_atTop_ciSup (terminal_mono C x hx) hb
  rw [stationary, hl.limUnder_eq]
  exact hl

theorem root_boundary : Boundary n (stationary R C.rate) := by
  constructor
  · intro x hx
    exact isClosed_Icc.mem_of_tendsto (root_limit C x hx) (Eventually.of_forall fun k =>
      chain_range C _ (boundary_terminal D n).1 k x hx)
  · intro x hx
    apply tendsto_nhds_unique (root_limit C x (by omega))
    simp only [(fun k => (chain_boundary C _ (boundary_terminal D n) k).2 x hx)]
    exact tendsto_const_nhds

theorem root_bracket (k : ℕ) (x : Counts D) (hx : size x ≤ n) :
    chain R C.rate k terminal x ≤ stationary R C.rate x ∧
    stationary R C.rate x ≤ chain R C.rate k (fun _ => 1) x := by
  constructor
  · exact ge_of_tendsto (root_limit C x hx) ((eventually_ge_atTop k).mono
      (fun _ h => terminal_mono C x hx h))
  · apply le_of_tendsto (root_limit C x hx)
    filter_upwards [eventually_ge_atTop k] with j hj
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [chain, Function.iterate_add_apply]
    exact chain_mono C _ _ (fun y hy => (chain_range C _ (boundary_terminal D n).1 l y hy).2)
      k x hx

end MigrationCounts
