module

public import SharpSmall.Results

@[expose] public section

namespace SharpSmallChallenge
open SharpSmall Finset Filter
open scoped Classical BigOperators Topology

theorem two_smallest_exchange (u v s x : ℝ) (hu : 0 ≤ u ∧ u ≤ 1)
    (hv : 0 ≤ v ∧ v ≤ 1) (hs : 0 ≤ s ∧ s ≤ 2/3) (hx : 0 ≤ x ∧ x ≤ s) :
    excess u x + excess v (s-x) ≤ max (excess u s) (excess v s) :=
  SharpSmall.two_smallest_exchange u v s x hu hv hs hx

theorem unary_binary (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsGreatest {z | ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ z =
      (Real.sqrt (1-excess (a⁻¹^2) x))⁻¹} (unary a) ∧
    IsLeast {z | ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ z=x^3/a^2+(1-x)^3/b^2} ((a+b)⁻¹^2) :=
  SharpSmall.unary_binary a b ha hb

theorem unary_increment (a : ℝ) (ha : 1 ≤ a) :
    unary a - a ≤ 3 / Real.sqrt 5 - 1 ∧
    (unary a - a = 3 / Real.sqrt 5 - 1 ↔ a = 1) :=
  SharpSmall.unary_increment a ha

theorem integer_budget (h t j r : ℕ) (hr : r ≤ 1) (nodes : 2*t+j ≤ 2*h+r)
    (d : ℝ) (d0 : 0 < d) (d1 : d < 1/2) :
    (t : ℝ) + (j : ℝ)*d ≤ (h : ℝ) + (r : ℝ)*d ∧
    ((t : ℝ) + (j : ℝ)*d = (h : ℝ) + (r : ℝ)*d ↔ t = h ∧ j = r) :=
  SharpSmall.integer_budget h t j r hr nodes d d0 d1

theorem reduced_sharp_capacity (q : ℕ) (hq : 1 ≤ q) :
    IsGreatest (reducedCapacities q) (sharpC q) :=
  SharpSmall.reduced_sharp_capacity q hq

theorem reduced_equality (q : ℕ) (T : ReducedSkeleton)
    (size : T.nodes ≤ q) (optimal : T.capacity = sharpC q) :
    T.nodes = q ∧ T.terminals = (q+1)/2 ∧ T.unaryNodes = (q+1)%2 ∧ T.unaryAtTerminal :=
  SharpSmall.reduced_equality q T size optimal

theorem initial_ratios : ratio 2 = 4/27 ∧ ratio 3 = 1/4 :=
  SharpSmall.initial_ratios

theorem sharp_absolute (q : ℕ)
    (sandwich : ∀ n : ℕ, q < n → ratio q ≤ fraction n q ∧
      fraction n q ≤ ratio q * (n : ℝ)^3 / ((n : ℝ)*(n-1)*(n-2))) :
    sInf {z : ℝ | ∃ n > q, fraction n q=z} = ratio q ∧
    Tendsto (fun n => fraction n q) atTop (𝓝 (ratio q)) :=
  SharpSmall.sharp_absolute q sandwich

end SharpSmallChallenge
