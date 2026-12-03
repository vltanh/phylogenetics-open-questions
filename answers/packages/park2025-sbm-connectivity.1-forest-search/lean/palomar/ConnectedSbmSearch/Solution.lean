module

public import ConnectedSbmSearch.Main

@[expose] public section

open scoped BigOperators

open ConnectedSbmSearch

namespace ConnectedSbmSearchChallenge

/-- Theorem 1, feasible partitions and bases have the same image. -/
theorem projection_support {n : Nat} (edges : Finset (Edge n)) (lo hi : Nat)
    (hEdges : canonical edges) (hLo : (components edges).card ≤ lo)
    (hRange : lo ≤ hi ∧ hi ≤ n) (blocks : Partition n) :
    feasible edges lo hi blocks ↔
      ∃ X ∈ states edges lo hi, project edges X = blocks :=
  ConnectedSbmSearch.projection_support edges lo hi hEdges hLo hRange blocks

/-- Theorem 1, the forest and auxiliary choices multiply. -/
theorem basis_multiplicity {n : Nat} (edges : Finset (Edge n)) (lo hi : Nat)
    (hEdges : canonical edges) (hLo : (components edges).card ≤ lo)
    (hRange : lo ≤ hi ∧ hi ≤ n) (blocks : Partition n)
    (hBlocks : feasible edges lo hi blocks) :
    ((states edges lo hi).filter (fun X => project edges X = blocks)).card =
      multiplicity edges lo hi blocks :=
  ConnectedSbmSearch.basis_multiplicity edges lo hi hEdges hLo hRange blocks hBlocks

/-- Theorem 1, total mass on the fiber equals the original partition weight. -/
theorem corrected_fiber_weight {n : Nat} (edges : Finset (Edge n)) (lo hi : Nat)
    (hEdges : canonical edges) (hLo : (components edges).card ≤ lo)
    (hRange : lo ≤ hi ∧ hi ≤ n) (blocks : Partition n)
    (hBlocks : feasible edges lo hi blocks) (weight : Partition n → ℝ) :
    (∑ X ∈ (states edges lo hi).filter (fun X => project edges X = blocks),
      liftedWeight edges lo hi weight X) = weight blocks :=
  ConnectedSbmSearch.corrected_fiber_weight edges lo hi hEdges hLo hRange blocks hBlocks weight

/-- Theorem 2, the common rank-minus-one set gives symmetric proposals. -/
theorem down_up_symmetric {Elt : Type*} [DecidableEq Elt]
    (groundSet : Finset Elt) (bases : Finset (Finset Elt)) (r : Nat)
    (hRank : ∀ x ∈ bases, x.card = r) (hGround : ∀ x ∈ bases, x ⊆ groundSet)
    (x y : Finset Elt) (hx : x ∈ bases) (hy : y ∈ bases) :
    downUp groundSet bases x y = downUp groundSet bases y x :=
  ConnectedSbmSearch.down_up_symmetric groundSet bases r hRank hGround x y hx hy

/-- Theorem 2, every lifted state is reachable by positive exchanges. -/
theorem basis_exchange_path {n : Nat} (edges : Finset (Edge n)) (lo hi : Nat)
    (hEdges : canonical edges) (hLo : (components edges).card ≤ lo)
    (hRange : lo ≤ hi ∧ hi ≤ n) (x y : Finset (Element n (hi - lo)))
    (hx : x ∈ states edges lo hi) (hy : y ∈ states edges lo hi) :
    ∃ steps ≤ n - lo, ∃ route : Nat → Finset (Element n (hi - lo)),
      route 0 = x ∧ route steps = y ∧
      ∀ i < steps, 0 < downUp (ground edges (hi - lo)) (states edges lo hi)
        (route i) (route (i + 1)) :=
  ConnectedSbmSearch.basis_exchange_path edges lo hi hEdges hLo hRange x y hx hy

/-- Theorem 2, detailed balance including the diagonal. -/
theorem metropolis_balanced {State : Type*} [Fintype State] [DecidableEq State]
    (q : State → State → ℝ) (weight : State → ℝ)
    (hSymmetric : ∀ x y, q x y = q y x) (hPositive : ∀ x, 0 < weight x) :
    ∀ x y, normalize weight x * metropolis q weight x y =
      normalize weight y * metropolis q weight y x :=
  ConnectedSbmSearch.metropolis_balanced q weight hSymmetric hPositive

/-- Theorem 2, the entropy-drop expression underlying the comparison. -/
theorem rowwise_entropy_dissipation {State : Type*} [Fintype State]
    (law : State → ℝ) (kernel : State → State → ℝ) (f : State → ℝ)
    (hLaw : isLaw law) (hKernel : isStochastic kernel) (hInvariant : pushLaw kernel law = law)
    (hF : ∀ x, 0 ≤ f x) :
    entropy law f - entropy law (applyKernel kernel f) =
      ∑ x, law x * sInf {value : ℝ | ∃ a > 0,
        value = ∑ y, kernel x y * jensenTerm (f y) a} :=
  ConnectedSbmSearch.rowwise_entropy_dissipation law kernel f hLaw hKernel hInvariant hF

/-- Theorem 2, transfer the continuous range bound to one discrete entropy step.
The uniform matroid down-up contraction is supplied by the source theorem. -/
theorem entropy_comparison {State : Type*} [Fintype State]
    (u pi : State → ℝ) (q p : State → State → ℝ) (f : State → ℝ)
    (low high decay : ℝ) (hLow : 0 < low) (hHigh : low ≤ high)
    (hDecay : 0 ≤ decay ∧ decay ≤ 1)
    (hU : isLaw u) (hPi : isLaw pi) (hQ : isStochastic q) (hP : isStochastic p)
    (hInvQ : pushLaw q u = u) (hInvP : pushLaw p pi = pi)
    (hF : ∀ x, 0 ≤ f x)
    (hFlow : ∀ x y, low * u x * q x y ≤ pi x * p x y)
    (hDom : ∀ x, pi x ≤ high * u x)
    (hBase : entropy u (applyKernel q f) ≤ (1 - decay) * entropy u f) :
    entropy pi (applyKernel p f) ≤ (1 - low * decay / high) * entropy pi f :=
  ConnectedSbmSearch.entropy_comparison u pi q p f low high decay hLow hHigh hDecay hU hPi hQ hP hInvQ hInvP hF hFlow hDom hBase

/-- Theorem 2, Pinsker and iteration give the stated TV bound
once the one-step contraction is available. -/
theorem total_variation_from_entropy {State : Type*} [Fintype State]
    (pi : State → ℝ) (p : State → State → ℝ) (initial : State → ℝ)
    (r ratio : ℝ) (t : Nat) (hr : 1 ≤ r) (hRatio : 1 ≤ ratio)
    (hPi : isLaw pi) (hKernel : isStochastic p) (hInitial : isLaw initial)
    (hPositive : ∀ x, 0 < pi x)
    (hInitialBound : entropy pi (fun x => initial x / pi x) ≤
      Real.log ((Fintype.card State : ℝ) * ratio))
    (hStep : ∀ law, isLaw law →
      entropy pi (fun x => pushLaw p law x / pi x) ≤
        (1 - 1 / (r * ratio)) * entropy pi (fun x => law x / pi x)) :
    tvDistance (advance p initial t) pi ≤
      Real.sqrt (Real.log ((Fintype.card State : ℝ) * ratio) / 2) *
        Real.exp (-(t : ℝ) / (2 * r * ratio)) :=
  ConnectedSbmSearch.total_variation_from_entropy pi p initial r ratio t hr hRatio hPi hKernel hInitial hPositive hInitialBound hStep

/-- Proposition 3, every feasible two-block star partition is isolated under flips. -/
theorem star_flip_obstruction (x y : Partition 4)
    (hx : feasible star 2 2 x) (hy : feasible star 2 2 y) :
    ¬ transferVertex x y :=
  ConnectedSbmSearch.star_flip_obstruction x y hx hy

end ConnectedSbmSearchChallenge
