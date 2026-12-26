import GlobalSymmetry.Main

noncomputable section

open scoped Classical

namespace GlobalSymmetryChallenge
open GlobalSymmetry
open scoped BigOperators
variable {S A V E H L : Type} [DecidableEq S] [Fintype A] [Fintype V] [Fintype E]

/-- Theorem 3: lower bound. -/
theorem value_lower (p : Problem S) (x : Config p) :
    value p (head p x) ≤ energy p x := by
  exact GlobalSymmetry.value_lower p x

/-- Theorem 3: backtracking. -/
theorem value_attained (p : Problem S) (a : S) (ha : a ∈ domain p) :
    ∃ x : Config p, head p x = a ∧ energy p x = value p a := by
  exact GlobalSymmetry.value_attained p a ha

/-- Theorem 3: global optimum. -/
theorem bellman_exact (p : Problem S) :
    (∀ x : Config p, optimum p ≤ energy p x) ∧
      ∃ x : Config p, energy p x = optimum p := by
  exact GlobalSymmetry.bellman_exact p

/-- Theorem 3: any vertex-rooted problem. -/
theorem all_root_exact {R : Type} (rooted : R → Problem S) :
    ∀ r, (∀ x : Config (rooted r), optimum (rooted r) ≤ energy (rooted r) x) ∧
      ∃ x : Config (rooted r), energy (rooted r) x = optimum (rooted r) := by
  exact GlobalSymmetry.all_root_exact rooted

/-- Theorem 3: reuse identity. -/
theorem remove_incoming {I : Type} [Fintype I] [DecidableEq I]
    (m : I → ℚ) (i : I) : (∑ j, m j) - m i = (Finset.univ.erase i).sum m := by
  exact GlobalSymmetry.remove_incoming m i

/-- Theorem 3: state-pair count. -/
theorem directed_work_bound {V E : Type} [Fintype E]
    (ends : E → V × V) (d : V → ℕ) (K : ℕ) (hK : ∀ v, d v ≤ K) :
    directedTableWork ends d ≤ 2 * Fintype.card E * K^2 := by
  exact GlobalSymmetry.directed_work_bound ends d K hK

/-- Theorem 1: symmetry. -/
theorem asymmetry_zero_iff (Q : A → A → ℚ) : asymmetry Q = 0 ↔ symmetric Q := by
  exact GlobalSymmetry.asymmetry_zero_iff Q

/-- Theorem 1: simultaneous symmetry. -/
theorem simultaneous_symmetry_iff (ends : E → V × V) (Q : E → A → A → ℚ)
    (g : V → Equiv.Perm A) : edgeEnergy ends Q g = 0 ↔
      ∀ e, symmetric (relabel (Q e) (g (ends e).1) (g (ends e).2)) := by
  exact GlobalSymmetry.simultaneous_symmetry_iff ends Q g

/-- Theorem 1: transformation rule. -/
theorem orbit_energy (ends : E → V × V) (Q : E → A → A → ℚ)
    (h g : V → Equiv.Perm A) :
    edgeEnergy ends
      (fun e => relabel (Q e) (h (ends e).1) (h (ends e).2)) g =
    edgeEnergy ends Q (fun v => (g v).trans (h v)) := by
  exact GlobalSymmetry.orbit_energy ends Q h g

/-- Theorem 1: invariant feasibility. -/
theorem orbit_feasibility (ends : E → V × V) (Q : E → A → A → ℚ)
    (observed : Set V) (h : V → Equiv.Perm A) (hh : admissible observed h) :
    (∃ g, admissible observed g ∧ edgeEnergy ends Q g = 0) ↔
    (∃ g, admissible observed g ∧ edgeEnergy ends
      (fun e => relabel (Q e) (h (ends e).1) (h (ends e).2)) g = 0) := by
  exact GlobalSymmetry.orbit_feasibility ends Q observed h hh

/-- Theorem 1: invariant attainable scores. -/
theorem orbit_scores (ends : E → V × V) (Q : E → A → A → ℚ)
    (observed : Set V) (h : V → Equiv.Perm A) (hh : admissible observed h) :
    {c : ℚ | ∃ g, admissible observed g ∧ edgeEnergy ends Q g = c} =
    {c : ℚ | ∃ g, admissible observed g ∧ edgeEnergy ends
      (fun e => relabel (Q e) (h (ends e).1) (h (ends e).2)) g = c} := by
  exact GlobalSymmetry.orbit_scores ends Q observed h hh

/-- Theorem 1: actual tree-product law. -/
theorem tree_leaf_law_invariant [Fintype H]
    (root : L ⊕ H) (ends : E → (L ⊕ H) × (L ⊕ H))
    (pi : (L ⊕ H) → A → ℚ) (Q : E → A → A → ℚ)
    (g : (L ⊕ H) → Equiv.Perm A)
    (fixed : ∀ l, g (Sum.inl l) = Equiv.refl A) (ell : L → A) :
    leafLaw root ends (fun v i => pi v (g v i))
      (fun e => relabel (Q e) (g (ends e).1) (g (ends e).2)) ell =
    leafLaw root ends pi Q ell := by
  exact GlobalSymmetry.tree_leaf_law_invariant root ends pi Q g fixed ell

/-- Theorem 2: necessary alignment. -/
theorem symmetry_forces_alignment (R : V → V → Prop) (anchor : V)
    (connected : ∀ v, Relation.ReflTransGen R anchor v)
    (Q : V → V → A → A → ℚ) (pi : V → A → ℚ)
    (rows : ∀ u v, R u v → ∀ i, (∑ j, Q u v i j) = pi u i)
    (cols : ∀ u v, R u v → ∀ j, (∑ i, Q u v i j) = pi v j)
    (g : V → Equiv.Perm A) (fixed : g anchor = Equiv.refl A)
    (hs : ∀ u v, R u v → symmetric (relabel (Q u v) (g u) (g v))) :
    align pi anchor g := by
  exact GlobalSymmetry.symmetry_forces_alignment R anchor connected Q pi rows cols g fixed hs

/-- Theorem 2: complete criterion. -/
theorem distinct_marginal_criterion (R : V → V → Prop) (anchor : V)
    (connected : ∀ v, Relation.ReflTransGen R anchor v)
    (Q : V → V → A → A → ℚ) (pi : V → A → ℚ)
    (rows : ∀ u v, R u v → ∀ i, (∑ j, Q u v i j) = pi u i)
    (cols : ∀ u v, R u v → ∀ j, (∑ i, Q u v i j) = pi v j)
    (injective : ∀ v, Function.Injective (pi v))
    (observed : Set V) (ha : anchor ∈ observed)
    (candidate : V → Equiv.Perm A) (hc : align pi anchor candidate) :
    (∃ g, admissible observed g ∧
      ∀ u v, R u v → symmetric (relabel (Q u v) (g u) (g v))) ↔
    (admissible observed candidate ∧
      ∀ u v, R u v → symmetric (relabel (Q u v) (candidate u) (candidate v))) := by
  exact GlobalSymmetry.distinct_marginal_criterion R anchor connected Q pi rows cols injective observed ha candidate hc

/-- Theorem 4: exact finite certificate. -/
theorem fixture_coefficients :
    (coef0 identity4 identity4 = 0 ∧ coef1 identity4 = 0 ∧ coef2 identity4 = 24) ∧
    (coef0 trap4 trap4 = 64 ∧ coef1 trap4 = 0 ∧ coef2 trap4 = 16) ∧
    (∀ s u : Perm4, s ≠ identity4 ∨ u ≠ identity4 →
      40 ≤ coef0 s u - |coef1 s| - |coef2 s - 24|) ∧
    (∀ s : Perm4, s ≠ trap4 →
      384 ≤ (coef0 s trap4 - 64) - |coef1 s| - |coef2 s - 16|) ∧
    (∀ u : Perm4, u ≠ trap4 →
      384 ≤ (coef0 trap4 u - 64) - |coef1 trap4| - |coef2 trap4 - 16|) := by
  exact GlobalSymmetry.fixture_coefficients

/-- Theorem 4: literal matrix polynomial. -/
theorem fixture_polynomial (t : ℚ) (s u : Perm4) :
    fixtureScore t s u = coef0 s u + coef1 s * t + coef2 s * t^2 := by
  exact GlobalSymmetry.fixture_polynomial t s u

/-- Theorem 4: interval gaps. -/
theorem fixture_global_and_local (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    fixtureScore t identity4 identity4 = 24*t^2 ∧
    fixtureScore t trap4 trap4 = 64 + 16*t^2 ∧
    (∀ s u : Perm4, s ≠ identity4 ∨ u ≠ identity4 →
      24*t^2 + 40 ≤ fixtureScore t s u) ∧
    (∀ s : Perm4, s ≠ trap4 →
      fixtureScore t trap4 trap4 + 384 ≤ fixtureScore t s trap4) ∧
    (∀ u : Perm4, u ≠ trap4 →
      fixtureScore t trap4 trap4 + 384 ≤ fixtureScore t trap4 u) := by
  exact GlobalSymmetry.fixture_global_and_local t h0 h1

/-- Theorem 4: positive compatible edge laws. -/
theorem fixture_probability_matrices (t : ℚ) (h0 : 0 < t) (h1 : t < 1) :
    (∀ i j, 0 < (fixtureA i j + t * fixtureH i j) / 400) ∧
    (∀ i, (∑ j, (fixtureA i j + t * fixtureH i j) / 400) = 1/4) ∧
    (∀ j, (∑ i, (fixtureA i j + t * fixtureH i j) / 400) = 1/4) ∧
    (∀ i j, 0 < fixtureA i j / 400) ∧
    (∀ i, (∑ j, fixtureA i j / 400) = 1/4) ∧
    (∀ j, (∑ i, fixtureA i j / 400) = 1/4) ∧
    (∀ i j, 0 < fixtureB i j / 400) ∧
    (∀ i, (∑ j, fixtureB i j / 400) = 1/4) ∧
    (∀ j, (∑ i, fixtureB i j / 400) = 1/4) := by
  exact GlobalSymmetry.fixture_probability_matrices t h0 h1

/-- Theorem 4: positive-optimum unbounded ratio. -/
theorem unbounded_local_ratio (K : ℚ) (hK : 0 < K) :
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧
      0 < fixtureScore t identity4 identity4 ∧
      K * fixtureScore t identity4 identity4 < fixtureScore t trap4 trap4 := by
  exact GlobalSymmetry.unbounded_local_ratio K hK

end GlobalSymmetryChallenge
