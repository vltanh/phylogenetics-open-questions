import FiveCycle.Main

namespace FiveCycleChallenge

open FiveCycle
open scoped BigOperators

/-- Proposition 1: five normalized quartet rows. -/
theorem quartet_normalization (g x y z : ℝ) (k : Fin 5) :
    quartetTable g x y z k 0+quartetTable g x y z k 1+
      quartetTable g x y z k 2 = 1 := by
  exact FiveCycle.quartet_normalization g x y z k

/-- Proposition 1: literal CF aggregation equals the contrast chart. -/
theorem population_chart (g x y z : ℝ) :
    population g x y z = chart (ca g x y z) (cb g x y z)
      (cc g x y z) (cd g x y z) 0 := by
  exact FiveCycle.population_chart g x y z

/-- Proposition 1: four strictly positive contrasts. -/
theorem positive_contrasts (g x y z : ℝ) (h : Stochastic g x y z) :
    0 < ca g x y z ∧ 0 < cb g x y z ∧
    0 < cc g x y z ∧ 0 < cd g x y z := by
  exact FiveCycle.positive_contrasts g x y z h

/-- Propositions 1 and Theorem 5: unique zero and hybrid position. -/
theorem unique_zero (g x y z : ℝ) (h : Stochastic g x y z) (k : Fin 5) :
    contrasts (population g x y z) k = 0 ↔ k = 2 := by
  exact FiveCycle.unique_zero g x y z h k

/-- Proposition 2: row normalization. -/
theorem chart_row (A B C D E : ℝ) (i : Fin 5) :
    rowSum (chart A B C D E) i = 4 := by
  exact FiveCycle.chart_row A B C D E i

/-- Proposition 2: extraction from the linear chart. -/
theorem chart_contrasts (A B C D E : ℝ) :
    contrasts (chart A B C D E) = ![A,B,E,C,D] := by
  exact FiveCycle.chart_contrasts A B C D E

/-- Proposition 2: exact recovery of every matrix entry. -/
theorem linear_inverse (u : Fin 10 → ℝ)
    (hrow : ∀ i, rowSum (fromUpper u) i = 4) :
    fromUpper u = chart (delta (fromUpper u) 0 2) (delta (fromUpper u) 0 3)
      (delta (fromUpper u) 1 4) (delta (fromUpper u) 2 4)
      (delta (fromUpper u) 1 3) := by
  exact FiveCycle.linear_inverse u hrow

/-- Theorem 3: two compressed sum identities. -/
theorem sums (g x y z : ℝ) :
    ca g x y z+cd g x y z = (1-y)*(3+mixed g x z) ∧
    cb g x y z+cc g x y z = (y+3)*(1-mixed g x z) := by
  exact FiveCycle.sums g x y z

/-- Theorem 3: factored quadratic equation. -/
theorem factorization (g x y z t : ℝ) :
    polynomial (ca g x y z+cd g x y z) (cb g x y z+cc g x y z) t =
      4*(t-y)*(t+2+mixed g x z) := by
  exact FiveCycle.factorization g x y z t

/-- Theorem 3: stochastic mixed outer edge. -/
theorem mixed_bounds (g x y z : ℝ) (h : Stochastic g x y z) :
    0 < mixed g x z ∧ mixed g x z < 1 := by
  exact FiveCycle.mixed_bounds g x y z h

/-- Theorems 3 and 4: uniqueness of a positive root. -/
theorem positive_root_unique (S T u v : ℝ) (hc : 3*S+T < 12)
    (hu : 0 < u) (hv : 0 < v)
    (hpu : polynomial S T u = 0) (hpv : polynomial S T v = 0) : u = v := by
  exact FiveCycle.positive_root_unique S T u v hc hu hv hpu hpv

/-- Theorems 3 and 4: explicit radical root in the open unit interval. -/
theorem root_spec (S T : ℝ) (hS : 0 < S) (hc : 3*S+T < 12) :
    0 < middleRoot S T ∧ middleRoot S T < 1 ∧
    polynomial S T (middleRoot S T) = 0 := by
  exact FiveCycle.root_spec S T hS hc

/-- Theorem 3: complete parameter recovery. -/
theorem recover_forward (g x y z : ℝ) (h : Stochastic g x y z) :
    middleRoot (ca g x y z+cd g x y z) (cb g x y z+cc g x y z) = y ∧
    mass (cc g x y z) (cd g x y z) y = g ∧
    edge (cc g x y z) (cd g x y z) y = x ∧
    edge (cb g x y z) (ca g x y z) y = z := by
  exact FiveCycle.recover_forward g x y z h

/-- Theorem 3: global injectivity of the compressed stochastic map. -/
theorem population_injective (g x y z g' x' y' z' : ℝ)
    (h : Stochastic g x y z) (h' : Stochastic g' x' y' z')
    (heq : population g x y z = population g' x' y' z') :
    g=g' ∧ x=x' ∧ y=y' ∧ z=z' := by
  exact FiveCycle.population_injective g x y z g' x' y' z' h h' heq

/-- Theorem 4: complementary inheritance masses. -/
theorem balance (A B C D y : ℝ) (hy : y ≠ 1) (hy3 : y ≠ -3)
    (hp : polynomial (A+D) (B+C) y = 0) :
    mass C D y+mass B A y = 1 := by
  exact FiveCycle.balance A B C D y hy hy3 hp

/-- Theorem 4: positive edge recovery and both contrast identities. -/
theorem pair_inverse (U V y : ℝ) (hU : 0 < U) (hV : 0 < V)
    (hy0 : 0 < y) (hy1 : y < 1) (hedge : 3*U*(1-y) < V*(y+3)) :
    0 < mass U V y ∧ 0 < edge U V y ∧ edge U V y < 1 ∧
    mass U V y*(y+3)*(1-edge U V y) = U ∧
    mass U V y*(1-y)*(edge U V y+3) = V := by
  exact FiveCycle.pair_inverse U V y hU hV hy0 hy1 hedge

/-- Theorem 4: constructive stochastic sufficiency. -/
theorem inverse_certificate (A B C D y : ℝ) (h : Certificate A B C D y) :
    Stochastic (mass C D y) (edge C D y) y (edge B A y) ∧
    ca (mass C D y) (edge C D y) y (edge B A y) = A ∧
    cb (mass C D y) (edge C D y) y (edge B A y) = B ∧
    cc (mass C D y) (edge C D y) y (edge B A y) = C ∧
    cd (mass C D y) (edge C D y) y (edge B A y) = D := by
  exact FiveCycle.inverse_certificate A B C D y h

/-- Theorem 4: radical membership test implies the inverse certificate. -/
theorem image_test_certificate (A B C D : ℝ) (h : ImageTest A B C D) :
    Certificate A B C D (middleRoot (A+D) (B+C)) := by
  exact FiveCycle.image_test_certificate A B C D h

/-- Theorem 4: necessity of all image tests. -/
theorem forward_image_test (g x y z : ℝ) (h : Stochastic g x y z) :
    ImageTest (ca g x y z) (cb g x y z) (cc g x y z) (cd g x y z) := by
  exact FiveCycle.forward_image_test g x y z h

/-- Theorem 4: complete stochastic-image equivalence. -/
theorem image_iff (A B C D : ℝ) :
    ImageTest A B C D ↔ ∃ g x y z, Stochastic g x y z ∧
      ca g x y z = A ∧ cb g x y z = B ∧ cc g x y z = C ∧ cd g x y z = D := by
  exact FiveCycle.image_iff A B C D

/-- Theorem 5: exhaustive twelve circular-order representatives. -/
theorem orders_complete (a b c d : Fin 5) (h : [0,a,b,c,d].Nodup) (hd : a < d) :
    ![0,a,b,c,d] ∈ orders := by
  exact FiveCycle.orders_complete a b c d h hd

/-- Theorem 5: strict negative certificate for every incorrect order. -/
theorem unique_order (A B C D : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (o : Order) (ho : o ∈ orders) :
    NonnegativeOrder (chart A B C D 0) o ↔ o = ![0,1,2,3,4] := by
  exact FiveCycle.unique_order A B C D hA hB hC hD o ho

/-- Theorem 6: global one-half Lipschitz bound for the two collapsed parameters. -/
theorem collapsed_stability (y w y' w' e : ℝ)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hy0' : 0 ≤ y') (hy1' : y' ≤ 1) (hw0' : 0 ≤ w') (hw1' : w' ≤ 1)
    (hS : |(1-y)*(3+w)-(1-y')*(3+w')| ≤ e)
    (hT : |(3+y)*(1-w)-(3+y')*(1-w')| ≤ e) :
    |y-y'| ≤ e/2 ∧ |w-w'| ≤ e/2 := by
  exact FiveCycle.collapsed_stability y w y' w' e hy0 hy1 hw0 hw1 hy0' hy1' hw0' hw1' hS hT

/-- Theorem 5: every rotation identifies the same hybrid component. -/
theorem rotated_zero (g x y z : ℝ) (hs : Stochastic g x y z) (h k : Fin 5) :
    contrasts (reorder (population g x y z) (fun i => i+h)) k = 0 ↔
      h+(![4,2,0,3,1] k) = 0 := by
  exact FiveCycle.rotated_zero g x y z hs h k

/-- Theorem 5: reversal exchanges parents and outer edges. -/
theorem parental_reversal (g x y z : ℝ) :
    reorder (population g x y z) ![0,4,3,2,1] = population (1-g) z y x := by
  exact FiveCycle.parental_reversal g x y z

end FiveCycleChallenge
