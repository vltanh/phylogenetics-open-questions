module
public import DependentScores.Boundary
public import DependentScores.Corrector
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DependentScores
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

variable {K : X → X → ℝ} {p g h : X → ℝ}

open Filter Topology

theorem span_exists (h : X → ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ i j, |h i - h j| ≤ B := by
  refine ⟨1+2*∑ i, |h i|, by positivity, ?_⟩
  intro i j
  have ub (x) : |h x| ≤ ∑ i, |h i| :=
    single_le_sum (f := fun i => |h i|) (fun y _ => abs_nonneg _) (mem_univ x)
  linarith only [abs_sub (h i) (h j),ub i,ub j]

theorem rare (m : Model K p) (h : X → ℝ) (E : ℕ → Point X → Prop)
    (δ : ℝ) (d : 0 < δ)
    (tails : ∀ᶠ n : ℕ in atTop, ∀ t, E n t → n*δ ≤ 2*|t.value|) :
    Summable (fun n => run K p h n (event (E n))) := by
  obtain ⟨B,_,span⟩ := span_exists h
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left (64*B^4 / δ^4))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [tails,eventually_gt_atTop 0] with n big pos
  have nonneg : 0 ≤ run K p h n (event (E n)) := by
    apply le_trans (run_const m h n 0).ge
    exact run_mono m h n fun t => ite_nonneg zero_le_one le_rfl
  rw [Real.norm_of_nonneg nonneg]
  have pn : (0:ℝ) < n := by positivity
  have e (t : Point X) : ((n:ℝ)*δ/2)^4 * event (E n) t ≤ t.value^4 := by
    unfold event
    split
    next z =>
      rw [mul_one]
      have u := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ n*δ/2)
        (show (n:ℝ)*δ/2 ≤ |t.value| by linarith [big t z]) 4
      rwa [Even.pow_abs (by decide : Even 4)] at u
    rw [mul_zero]
    positivity
  have u := (run_mono m h n e).trans (fourth m h B (bounded m h B span) n)
  rw [run_scale] at u
  field_simp at u ⊢
  linarith only [u]

theorem strict_success (m : Model K p) (g h : X → ℝ) (pos : 0 < avg p g) :
    Summable (fun n => run K p h n (event fun t => total p g h n t < 1)) := by
  obtain ⟨B,_,span⟩ := span_exists h
  apply rare m h _ (avg p g) pos
  have lim : Tendsto (fun n : ℕ => (n:ℝ)*avg p g) atTop atTop :=
    Tendsto.atTop_mul_const pos tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (eventually_ge_atTop (2*(B+1)))] with n large
  intro t e
  unfold total at e
  linarith only [e,(abs_le.mp (span t.start t.last)).1,large,neg_le_abs t.value]

theorem strict_loss (m : Model K p) (g h : X → ℝ) (neg : avg p g < 0) :
    Summable (fun n => run K p h n (event fun t => 0 ≤ total p g h n t)) := by
  obtain ⟨B,_,span⟩ := span_exists h
  apply rare m h _ (-avg p g) (by linarith)
  have lim : Tendsto (fun n : ℕ => (n:ℝ)*(-avg p g)) atTop atTop :=
    Tendsto.atTop_mul_const (by linarith) tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (eventually_ge_atTop (2*B))] with n large
  intro t e
  unfold total at e
  linarith only [e,(abs_le.mp (span t.start t.last)).2,large,le_abs_self t.value]

theorem criterion (m : Model K p) (g h : X → ℝ) :
    Tendsto (fun n => run K p h n (event fun t => total p g h n t < 1)) atTop (𝓝 0) ↔
      0 < avg p g := by
  refine ⟨?_,fun ha => (strict_success m g h ha).tendsto_atTop_zero⟩
  intro lim
  rcases lt_trichotomy (avg p g) 0 with neg|tie|pos
  · have e := lim.add (strict_loss m g h neg).tendsto_atTop_zero
    have z : (1:ℝ) ≤ 0 + 0 := by
      apply ge_of_tendsto e
      filter_upwards with n
      rw [← run_add]
      apply le_trans (run_const m h n 1).ge
      apply run_mono m
      intro t
      unfold event
      split_ifs <;> linarith
    norm_num at z
  · obtain ⟨B,b,span⟩ := span_exists h
    rcases (var_bounds m h B (bounded m h B span)).1.eq_or_lt with flat|pos
    · have z := ge_of_tendsto (lim.const_mul (B+2))
        (Eventually.of_forall fun n => no_variance m g h B span tie flat.symm n)
      norm_num at z
    have vlim : Tendsto (fun n : ℕ => (n:ℝ)*avg p (variance K h)) atTop atTop :=
      Tendsto.atTop_mul_const pos tendsto_natCast_atTop_atTop
    have z : avg p (variance K h)^2 / (5120*B^4) ≤ 0 := by
      apply ge_of_tendsto lim
      filter_upwards [vlim.eventually (eventually_ge_atTop (4*B^2)),
        eventually_gt_atTop 0] with n en hn
      apply le_trans (boundary_prob m g h B span tie n hn en b pos)
      apply run_mono m
      intro t
      unfold event
      split_ifs <;> linarith
    exact False.elim ((not_le_of_gt (by positivity)) z)
  exact pos

theorem consistency (m : Model K p) (irr : joined K) (g : X → ℝ) :
    ∃ h, poisson K p g h ∧
      (Tendsto (fun n => run K p h n (event fun t => total p g h n t < 1)) atTop (𝓝 0) ↔
        0 < avg p g) := by
  obtain ⟨h,e⟩ := corrector K p g m.rows m.prob m.stat irr
  exact ⟨h,e,criterion m g h⟩

end DependentScores
