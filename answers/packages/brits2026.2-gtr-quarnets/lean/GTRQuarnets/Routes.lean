module

public import GTRQuarnets.Rates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X : Type} [Fintype X] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

def Rates.channels (r : Rates d) : Channels d where
  edge := r.edge
  empty i := by simp [Rates.edge]
  strict _ ht := r.strict ht

namespace Route

theorem nonempty (u : Route) : Finset.univ.Nonempty (α := Fin u.n) := by
  by_contra he
  have e := Finset.not_nonempty_iff_eq_empty.mp he
  have t := u.law.total
  simp [e] at t

def arm (u : Route) (r : Channels d) : Arm d where
  val i := ∑ s, u.law.weight s * (r.edge (u.law.length s)).val i
  unit := by simp [Arm.unit, u.law.total]
  pos i := Finset.sum_pos (fun s _ => mul_pos (u.law.pos s) ((r.edge _).pos i)) u.nonempty

theorem strict (u : Route) (r : Channels d) : (u.arm r).strict := by
  intro i hi
  apply lt_of_lt_of_eq _ u.law.total
  apply Finset.sum_lt_sum_of_nonempty u.nonempty
  intro s _
  exact mul_lt_of_lt_one_right (u.law.pos s) (r.strict _ (u.law.long s) i hi)

omit [Fintype X] in
theorem spectrum (u : Route) {K : Family X} {r : Channels d}
    (ke : ∀ t, K t = kernel pi phi (r.edge t).val) :
    u.eval K = kernel pi phi (u.arm r).val := by
  funext x y
  simp only [eval, ke, kernel, arm, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  ring

end Route

def terminalArm (z : Option Route) (r : Channels d) : Arm d :=
  match z with
  | none => r.edge 0
  | some u => u.arm r

omit [Fintype X] in
theorem terminal_spectrum (z : Option Route) {K : Family X} {r : Channels d}
    (ke : ∀ t, K t = kernel pi phi (r.edge t).val) :
    terminal z K = kernel pi phi (terminalArm z r).val := by
  cases z with
  | none => exact ke 0
  | some u => exact u.spectrum ke

theorem product_spectrum (h : stationaryBasis pi phi) (a b : Arm d) :
    pathProduct (kernel pi phi a.val) (kernel pi phi b.val) =
      kernel pi phi (a.comp b).val := by
  funext x y
  exact kernel_comp h a b x y

omit [Fintype X] in
theorem mixed_spectrum (pi : X → ℝ) (phi : Mode d → X → ℝ) (a b : Arm d)
    {w : ℝ} (lo : 0 < w) (hi : w < 1) :
    pathMix w (kernel pi phi a.val) (kernel pi phi b.val) =
      kernel pi phi (a.mix b w lo hi).val := by
  funext x y
  exact kernel_mix pi phi a b lo hi x y

end GTRQuarnets
