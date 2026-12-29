import Mathlib

/-! Canonical definitions. No theorem from the proof library is imported here. -/
noncomputable section

open scoped Classical

namespace GlobalSymmetry

open scoped BigOperators

variable {S : Type} [DecidableEq S]

def minimum (d : Finset S) (hd : d.Nonempty) (f : S → ℚ) : ℚ :=
  (d.image f).min' (hd.image f)

/-- A finite rooted tree of finite-domain optimization problems. Children are
independent subtrees; the constructor permits every finite branching degree. -/
inductive Problem (S : Type) where
  | node (domain : Finset S) (nonempty : domain.Nonempty)
      (unary : S → ℚ) (n : ℕ) (edge : Fin n → S → S → ℚ)
      (child : Fin n → Problem S) : Problem S

def domain : Problem S → Finset S
  | .node d _ _ _ _ _ => d

def domain_nonempty : (p : Problem S) → (domain p).Nonempty
  | .node _ h _ _ _ _ => h

/-- Literal assignments, with domain membership imposed at every vertex. -/
def Config : Problem S → Type
  | .node d _ _ n _ child => {a : S // a ∈ d} × ((i : Fin n) → Config (child i))

def head : (p : Problem S) → Config p → S
  | .node _ _ _ _ _ _, x => x.1.1

def energy : (p : Problem S) → Config p → ℚ
  | .node _ _ u _ edge child, x =>
      u x.1.1 + ∑ i, (edge i x.1.1 (head (child i) (x.2 i)) + energy (child i) (x.2 i))

/-- The actual bottom-up Bellman recurrence, with finite minima, not a global
optimality predicate supplied as a hypothesis. -/
def value : Problem S → S → ℚ
  | .node _ _ u _ edge child, a =>
      u a + ∑ i, minimum (domain (child i)) (domain_nonempty (child i))
        (fun b => edge i a b + value (child i) b)

def optimum (p : Problem S) : ℚ := minimum (domain p) (domain_nonempty p) (value p)

section Matrices
variable {A V E : Type} [Fintype A] [Fintype V] [Fintype E]

def relabel (Q : A → A → ℚ) (s t : Equiv.Perm A) (i j : A) : ℚ := Q (s i) (t j)

def symmetric (Q : A → A → ℚ) : Prop := ∀ i j, Q i j = Q j i

def asymmetry (Q : A → A → ℚ) : ℚ := ∑ i, ∑ j, (Q i j - Q j i) ^ 2

def edgeEnergy (ends : E → V × V) (Q : E → A → A → ℚ)
    (g : V → Equiv.Perm A) : ℚ :=
  ∑ e, asymmetry (relabel (Q e) (g (ends e).1) (g (ends e).2))

def admissible (observed : Set V) (g : V → Equiv.Perm A) : Prop :=
  ∀ v ∈ observed, g v = Equiv.refl A

def align (pi : V → A → ℚ) (anchor : V) (g : V → Equiv.Perm A) : Prop :=
  ∀ v i, pi v (g v i) = pi anchor i

end Matrices

section Fixture
abbrev State4 := Fin 4
abbrev Perm4 := Equiv.Perm State4

def fixtureA : State4 → State4 → ℚ :=
  ![![94,1,2,3], ![1,90,4,5], ![2,4,88,6], ![3,5,6,86]]

def fixtureB : State4 → State4 → ℚ :=
  ![![68,15,1,16], ![15,64,8,13], ![1,8,89,2], ![16,13,2,69]]

def fixtureH : State4 → State4 → ℚ :=
  ![![0,1,-1,0], ![-1,0,1,0], ![1,-1,0,0], ![0,0,0,0]]

def identity4 : Perm4 := Equiv.refl _
def trap4 : Perm4 := Equiv.swap 2 3

def pairCost (Q : State4 → State4 → ℚ) (s t : Perm4) : ℚ :=
  asymmetry (relabel Q s t)

def fixtureScore (t : ℚ) (s u : Perm4) : ℚ :=
  pairCost (fun i j => fixtureA i j + t * fixtureH i j) s identity4 +
  pairCost fixtureA s identity4 + 2 * pairCost fixtureA u identity4 + pairCost fixtureB s u

/-- Constant, linear and quadratic coefficients of the literal score. -/
def coef0 (s u : Perm4) : ℚ :=
  2 * pairCost fixtureA s identity4 + 2 * pairCost fixtureA u identity4 + pairCost fixtureB s u

def coef1 (s : Perm4) : ℚ :=
  ∑ i, ∑ j, 2 * (fixtureA (s i) j - fixtureA (s j) i) *
    (fixtureH (s i) j - fixtureH (s j) i)

def coef2 (s : Perm4) : ℚ := pairCost fixtureH s identity4

end Fixture
section ProductAndCost
variable {A V E H L : Type} [Fintype A] [Fintype E]

def hiddenEquiv (g : H → Equiv.Perm A) : (H → A) ≃ (H → A) where
  toFun x := fun v => g v (x v)
  invFun x := fun v => (g v).symm (x v)
  left_inv x := by funext v; exact (g v).symm_apply_apply (x v)
  right_inv x := by funext v; exact (g v).apply_symm_apply (x v)

def jointWeight (root : V) (ends : E → V × V) (pi : V → A → ℚ)
    (Q : E → A → A → ℚ) (x : V → A) : ℚ :=
  pi root (x root) * ∏ e, Q e (x (ends e).1) (x (ends e).2) / pi (ends e).1 (x (ends e).1)

def leafLaw [Fintype H] (root : L ⊕ H) (ends : E → (L ⊕ H) × (L ⊕ H))
    (pi : (L ⊕ H) → A → ℚ) (Q : E → A → A → ℚ) (ell : L → A) : ℚ :=
  ∑ x : H → A, jointWeight root ends pi Q (Sum.elim ell x)

def directedTableWork {V E : Type} [Fintype E]
    (ends : E → V × V) (d : V → ℕ) : ℕ :=
  ∑ e, 2 * d (ends e).1 * d (ends e).2

end ProductAndCost

end GlobalSymmetry

-- END CANONICAL DEFINITIONS

namespace GlobalSymmetryChallenge
open GlobalSymmetry
open scoped BigOperators
variable {S A V E H L : Type} [DecidableEq S] [Fintype A] [Fintype V] [Fintype E]

/-- Theorem 3: lower bound. -/
theorem value_lower (p : Problem S) (x : Config p) :
    value p (head p x) ≤ energy p x := by
  sorry

/-- Theorem 3: backtracking. -/
theorem value_attained (p : Problem S) (a : S) (ha : a ∈ domain p) :
    ∃ x : Config p, head p x = a ∧ energy p x = value p a := by
  sorry

/-- Theorem 3: global optimum. -/
theorem bellman_exact (p : Problem S) :
    (∀ x : Config p, optimum p ≤ energy p x) ∧
      ∃ x : Config p, energy p x = optimum p := by
  sorry

/-- Theorem 3: any vertex-rooted problem. -/
theorem all_root_exact {R : Type} (rooted : R → Problem S) :
    ∀ r, (∀ x : Config (rooted r), optimum (rooted r) ≤ energy (rooted r) x) ∧
      ∃ x : Config (rooted r), energy (rooted r) x = optimum (rooted r) := by
  sorry

/-- Theorem 3: reuse identity. -/
theorem remove_incoming {I : Type} [Fintype I] [DecidableEq I]
    (m : I → ℚ) (i : I) : (∑ j, m j) - m i = (Finset.univ.erase i).sum m := by
  sorry

/-- Theorem 3: state-pair count. -/
theorem directed_work_bound {V E : Type} [Fintype E]
    (ends : E → V × V) (d : V → ℕ) (K : ℕ) (hK : ∀ v, d v ≤ K) :
    directedTableWork ends d ≤ 2 * Fintype.card E * K^2 := by
  sorry

/-- Theorem 1: symmetry. -/
theorem asymmetry_zero_iff (Q : A → A → ℚ) : asymmetry Q = 0 ↔ symmetric Q := by
  sorry

/-- Theorem 1: simultaneous symmetry. -/
theorem simultaneous_symmetry_iff (ends : E → V × V) (Q : E → A → A → ℚ)
    (g : V → Equiv.Perm A) : edgeEnergy ends Q g = 0 ↔
      ∀ e, symmetric (relabel (Q e) (g (ends e).1) (g (ends e).2)) := by
  sorry

/-- Theorem 1: transformation rule. -/
theorem orbit_energy (ends : E → V × V) (Q : E → A → A → ℚ)
    (h g : V → Equiv.Perm A) :
    edgeEnergy ends
      (fun e => relabel (Q e) (h (ends e).1) (h (ends e).2)) g =
    edgeEnergy ends Q (fun v => (g v).trans (h v)) := by
  sorry

/-- Theorem 1: invariant feasibility. -/
theorem orbit_feasibility (ends : E → V × V) (Q : E → A → A → ℚ)
    (observed : Set V) (h : V → Equiv.Perm A) (hh : admissible observed h) :
    (∃ g, admissible observed g ∧ edgeEnergy ends Q g = 0) ↔
    (∃ g, admissible observed g ∧ edgeEnergy ends
      (fun e => relabel (Q e) (h (ends e).1) (h (ends e).2)) g = 0) := by
  sorry

/-- Theorem 1: invariant attainable scores. -/
theorem orbit_scores (ends : E → V × V) (Q : E → A → A → ℚ)
    (observed : Set V) (h : V → Equiv.Perm A) (hh : admissible observed h) :
    {c : ℚ | ∃ g, admissible observed g ∧ edgeEnergy ends Q g = c} =
    {c : ℚ | ∃ g, admissible observed g ∧ edgeEnergy ends
      (fun e => relabel (Q e) (h (ends e).1) (h (ends e).2)) g = c} := by
  sorry

/-- Theorem 1: actual tree-product law. -/
theorem tree_leaf_law_invariant [Fintype H]
    (root : L ⊕ H) (ends : E → (L ⊕ H) × (L ⊕ H))
    (pi : (L ⊕ H) → A → ℚ) (Q : E → A → A → ℚ)
    (g : (L ⊕ H) → Equiv.Perm A)
    (fixed : ∀ l, g (Sum.inl l) = Equiv.refl A) (ell : L → A) :
    leafLaw root ends (fun v i => pi v (g v i))
      (fun e => relabel (Q e) (g (ends e).1) (g (ends e).2)) ell =
    leafLaw root ends pi Q ell := by
  sorry

/-- Theorem 2: necessary alignment. -/
theorem symmetry_forces_alignment (R : V → V → Prop) (anchor : V)
    (connected : ∀ v, Relation.ReflTransGen R anchor v)
    (Q : V → V → A → A → ℚ) (pi : V → A → ℚ)
    (rows : ∀ u v, R u v → ∀ i, (∑ j, Q u v i j) = pi u i)
    (cols : ∀ u v, R u v → ∀ j, (∑ i, Q u v i j) = pi v j)
    (g : V → Equiv.Perm A) (fixed : g anchor = Equiv.refl A)
    (hs : ∀ u v, R u v → symmetric (relabel (Q u v) (g u) (g v))) :
    align pi anchor g := by
  sorry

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
  sorry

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
  sorry

/-- Theorem 4: literal matrix polynomial. -/
theorem fixture_polynomial (t : ℚ) (s u : Perm4) :
    fixtureScore t s u = coef0 s u + coef1 s * t + coef2 s * t^2 := by
  sorry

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
  sorry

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
  sorry

/-- Theorem 4: positive-optimum unbounded ratio. -/
theorem unbounded_local_ratio (K : ℚ) (hK : 0 < K) :
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧
      0 < fixtureScore t identity4 identity4 ∧
      K * fixtureScore t identity4 identity4 < fixtureScore t trap4 trap4 := by
  sorry

end GlobalSymmetryChallenge
