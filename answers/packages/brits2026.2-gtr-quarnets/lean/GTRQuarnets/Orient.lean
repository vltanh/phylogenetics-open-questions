module

public import GTRQuarnets.Observation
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

theorem join_switch (L R : Trinet d) :
    join R L = fun i j k l => join L R k l i j := by
  funext i j k l
  unfold join
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem Across.switch {L R : Trinet d} (hL : UnitPairs L) (hR : UnitPairs R)
    (test : Across (join L R)) : Across (join R L) := by
  intro i j k l
  rw [join_switch]
  simp only [hL.right_end, hL.right_other]
  rw [Across.expansion hR test]
  apply Finset.sum_congr rfl
  intro h _
  rw [Across.right_first hL hR test k h i, Across.right_second hL hR test h l j]

def Triangle.exchange (p : Triangle d) : Triangle d where
  f := p.f
  A := p.B
  B := p.A
  hf0 := p.hf0
  hf := p.hf
  hA := p.hB
  hB := p.hA
  weights := by rw [add_comm]; exact p.weights

theorem Triangle.exchange_bounded {p : Triangle d} (h : p.bounded) : p.exchange.bounded := by
  intro i
  rw [add_comm]
  exact h i

theorem Triangle.exchange_m (p : Triangle d) (i : Mode d) : p.exchange.m i = p.n i := by
  unfold m leftPair exchange n rightPair
  ring

theorem Triangle.exchange_n (p : Triangle d) (i : Mode d) : p.exchange.n i = p.m i := by
  unfold m leftPair exchange n rightPair
  ring

theorem Triangle.exchange_left (p : Triangle d) (i : Mode d) : p.exchange.U i = p.V i := by
  change Real.sqrt (p.f i * p.exchange.m i / p.exchange.n i) = _
  rw [p.exchange_m, p.exchange_n]
  rfl

theorem Triangle.exchange_right (p : Triangle d) (i : Mode d) : p.exchange.V i = p.U i := by
  change Real.sqrt (p.f i * p.exchange.n i / p.exchange.m i) = _
  rw [p.exchange_m, p.exchange_n]
  rfl

theorem Triangle.exchange_hybrid (p : Triangle d) (i : Mode d) : p.exchange.Z i = p.Z i := by
  change Real.sqrt (p.exchange.m i * p.exchange.n i / p.f i) = _
  rw [p.exchange_m, p.exchange_n, mul_comm]
  rfl

theorem Triangle.exchange_norm (p : Triangle d) (pi : X → ℝ) (phi : Mode d → X → ℝ) :
    reverseLeaves (p.norm (productMoment pi phi)) = p.exchange.norm (productMoment pi phi) := by
  funext i j k
  rw [reverseLeaves, norm, norm, p.exchange_left, p.exchange_right, p.exchange_hybrid,
    productMoment_swap pi phi j i k]
  unfold exchange
  ring

theorem Across.star_right (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (p : Triangle d) : ¬ Across (join (p.norm (productMoment pi phi)) (productMoment pi phi)) := by
  intro test
  apply triangle_not_star hd h p
  funext i j k
  rw [← Across.right_first (normalized_pairs h p) (stationary_pairs h) test,
    productMoment_cycle pi phi k j i, productMoment_cycle pi phi i k j,
    productMoment_swap pi phi j i k]

end GTRQuarnets
