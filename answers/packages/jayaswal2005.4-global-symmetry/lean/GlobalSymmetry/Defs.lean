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
