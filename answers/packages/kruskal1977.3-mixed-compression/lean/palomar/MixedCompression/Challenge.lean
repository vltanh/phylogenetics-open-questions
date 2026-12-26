module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic
@[expose] public section

namespace MixedCompression
open Module
variable (K X Y W : Type*) [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]

/-- One homogeneous quadratic multiplication and its vector of output weights. -/
structure Gate where
  a : X →ₗ[K] K
  b : Y →ₗ[K] K
  c : X →ₗ[K] K
  e : Y →ₗ[K] K
  w : W

variable {K X Y W}

def Gate.eval (g : Gate K X Y W) (x : X) (y : Y) : W :=
  ((g.a x + g.b y) * (g.c x + g.e y)) • g.w

/-- Substitution x = u + Hy on a first-input subspace. -/
def Gate.restrict (g : Gate K X Y W) (U : Submodule K X) (H : Y →ₗ[K] X) : Gate K U Y W :=
  ⟨g.a.comp U.subtype, g.a.comp H + g.b,
   g.c.comp U.subtype, g.c.comp H + g.e, g.w⟩

def Gate.vanishes (g : Gate K X Y W) (U : Submodule K X) (H : Y →ₗ[K] X) : Prop :=
  ∀ (u : X), u ∈ U → ∀ y, g.eval (u + H y) y = 0

def Gate.pure (g : Gate K X Y W) : Prop := g.a = 0 ∨ g.c = 0

def evalList (l : List (Gate K X Y W)) (x : X) (y : Y) : W :=
  (l.map (fun g => g.eval x y)).sum

def Separated (l : List (Gate K X Y W)) : Prop := ∀ g ∈ l,
  g.b = 0 ∧ g.c = 0

def Gate.cross1 (g : Gate K X Y W) : Gate K X Y W := ⟨g.a,0,0,g.e,g.w⟩
def Gate.cross2 (g : Gate K X Y W) : Gate K X Y W := ⟨g.c,0,0,g.b,g.w⟩

def Gate.proportional (g : Gate K X Y W) : Prop :=
  (∃ t : K, g.a = t • g.c) ∨ ∃ t : K, g.c = t • g.a

noncomputable def Gate.cross (g : Gate K X Y W) : List (Gate K X Y W) := by
  classical
  exact if h : ∃ t : K, g.a = t • g.c then
    [⟨g.c,0,0,h.choose • g.e + g.b,g.w⟩]
  else if h : ∃ t : K, g.c = t • g.a then
    [⟨g.a,0,0,g.e + h.choose • g.b,g.w⟩]
  else [g.cross1,g.cross2]

/-- Injectivity of formation of weighted sums on the surviving gate indices. -/
def IndependentWeights {ι} (S : Finset ι) (g : ι → Gate K X Y W) : Prop :=
  ∀ t : ι → K, ∑ i ∈ S, (t i) • (g i).w = 0 → ∀ i ∈ S, t i = 0

def circuit {ι} (S : Finset ι) (g : ι → Gate K X Y W) (x : X) (y : Y) : W :=
  ∑ i ∈ S, (g i).eval x y

def outputSpan (F : X →ₗ[K] Y →ₗ[K] W) (U : Submodule K X) : Submodule K W :=
  Submodule.span K (Set.range (fun p : U × Y => F (p.1:X) p.2))

end MixedCompression

namespace MixedCompressionChallenge
open MixedCompression Module
variable {K X Y W ι : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]

theorem eliminate [FiniteDimensional K X] (F : X →ₗ[K] Y →ₗ[K] W) (faithful : Function.Injective F)
    (g : ι → Gate K X Y W) (S : Finset ι)
    (realizes : ∀ x y, F x y = circuit S g x y)
    (d : ℕ) (hd : d ≤ finrank K X) :
    ∃ (U : Submodule K X) (H : Y →ₗ[K] X) (A : Finset ι),
      finrank K U + d = finrank K X ∧ A.card + d = S.card ∧ A ⊆ S ∧
      ∀ (u : U) y, F ((u:X) + H y) y = circuit A g ((u:X) + H y) y := by
  sorry

theorem residual (F : X →ₗ[K] Y →ₗ[K] W) (g : ι → Gate K X Y W)
    (U : Submodule K X) (H : Y →ₗ[K] X) (A : Finset ι)
    (res : ∀ (u : U) y, F ((u:X) + H y) y = circuit A g ((u:X) + H y) y) :
    ∃ b : List (Gate K U Y W), Separated b ∧
      (∀ (u : U) y, F (u:X) y = evalList b u y) ∧ b.length ≤ 2*A.card ∧
      ((∀ i ∈ A, ((g i).restrict U H).proportional) → b.length ≤ A.card) := by
  sorry

theorem half_bound [FiniteDimensional K X] (F : X →ₗ[K] Y →ₗ[K] W)
    (faithful : Function.Injective F) (g : ι → Gate K X Y W) (S : Finset ι)
    (realizes : ∀ x y, F x y = circuit S g x y) (M : ℕ) (hM : M ≤ finrank K X) :
    ∃ (U : Submodule K X) (b : List (Gate K U Y W)),
      finrank K U = M ∧ Separated b ∧ (∀ (u : U) y, F (u:X) y = evalList b u y) ∧
      b.length + 2*(finrank K X-M) ≤ 2*S.card := by
  sorry

theorem dimension_bound [FiniteDimensional K X] (F : X →ₗ[K] Y →ₗ[K] W)
    (faithful : Function.Injective F) (g : ι → Gate K X Y W) (S : Finset ι)
    (realizes : ∀ x y, F x y = circuit S g x y) (M : ℕ) (hM : M ≤ finrank K X) :
    ∃ (U : Submodule K X) (b : List (Gate K U Y W)),
      finrank K U = M ∧ Separated b ∧ (∀ (u : U) y, F (u:X) y = evalList b u y) ∧
      b.length + 2 * finrank K X ≤ 2 * S.card + M := by
  sorry

theorem independent_exact (F : X →ₗ[K] Y →ₗ[K] W) (g : ι → Gate K X Y W)
    (U : Submodule K X) (H : Y →ₗ[K] X) (A : Finset ι)
    (res : ∀ (u : U) y, F ((u:X) + H y) y = circuit A g ((u:X) + H y) y)
    (ind : IndependentWeights A g) :
    ∃ b : List (Gate K U Y W), Separated b ∧
      (∀ (u : U) y, F (u:X) y = evalList b u y) ∧ b.length ≤ A.card := by
  sorry

theorem one_row [FiniteDimensional K X] (F : X →ₗ[K] Y →ₗ[K] W)
    (faithful : Function.Injective F) (g : ι → Gate K X Y W) (S : Finset ι)
    (realizes : ∀ x y, F x y = circuit S g x y) (nonzero : 1 ≤ finrank K X) :
    ∃ (U : Submodule K X) (b : List (Gate K U Y W)),
      finrank K U = 1 ∧ Separated b ∧ (∀ (u : U) y, F (u:X) y = evalList b u y) ∧
      b.length + (finrank K X-1) ≤ S.card := by
  sorry

theorem saturated_bound [FiniteDimensional K W] [FiniteDimensional K X] (F : X →ₗ[K] Y →ₗ[K] W)
    (faithful : Function.Injective F) (g : ι → Gate K X Y W) (S : Finset ι)
    (realizes : ∀ x y, F x y = circuit S g x y) (M : ℕ) (hM : M ≤ finrank K X)
    (wide : ∀ U : Submodule K X, finrank K U = M →
      S.card ≤ finrank K (outputSpan F U) + (finrank K X-M)) :
    ∃ (U : Submodule K X) (b : List (Gate K U Y W)),
      finrank K U = M ∧ Separated b ∧ (∀ (u : U) y, F (u:X) y = evalList b u y) ∧
      b.length + (finrank K X-M) ≤ S.card := by
  sorry

end MixedCompressionChallenge
