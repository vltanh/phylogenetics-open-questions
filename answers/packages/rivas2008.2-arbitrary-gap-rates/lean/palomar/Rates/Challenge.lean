import Rates.Defs

open scoped BigOperators

namespace Rates

/-- Theorem 1. All finite-time augmented endpoint probabilities normalize. -/
theorem endpoint_markov {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (valid : p.Valid) (t : ℝ) (nonneg : 0 ≤ t) :
    Markov (endpoint p t) := by
  sorry

/-- Theorem 1. Exact criterion for the sequence semigroup. -/
theorem endpoint_semigroup_iff {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (valid : p.Valid) :
    TimeSemigroup (endpoint p) ↔ p.birth = 0 ∨ ((∀ a, p.death a = 0) ∧ p.stationary) := by
  sorry

/-- Theorem 1 example. A strictly positive finite-time semigroup defect. -/
theorem unit_alphabet_defect :
    let p : Params Unit := ⟨fun _ _ => 0, fun _ => 1, 1, fun _ => 1⟩
    let t := Real.log 2 / 2
    endpoint p (t + t) [] [] - (∑' w, endpoint p t [] w * endpoint p t w []) =
      (17 : ℝ) / 488 := by
  sorry

/-- Theorem 2. Supremum of killed finite histories gives a stochastic semigroup. -/
theorem word_markov_semigroup {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (valid : p.Valid) (hasImmortal : Bool) :
    (∀ t, 0 ≤ t → Markov (wordProbability p hasImmortal t)) ∧
    TimeSemigroup (wordProbability p hasImmortal) := by
  sorry

/-- Theorems 2–3. Independent ordered families give exact terminal-word probabilities. -/
theorem family_factorization {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (valid : p.Valid) (t : ℝ) (nonneg : 0 ≤ t) (x y : Word A) :
    wordProbability p true t x y =
      convolveAll (immortal p t :: x.map (fun a => mortal p a t)) y := by
  sorry

/-- Theorem 3. First-event equations for mortal and immortal family coefficients. -/
theorem family_ode {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (valid : p.Valid) (t : ℝ) (nonneg : 0 ≤ t) (w : Word A) :
    (∀ a, HasDerivWithinAt (fun s => mortal p a s w)
      (mortalRhs p a t w) (Set.Ici 0) t) ∧
    HasDerivWithinAt (fun s => immortal p s w) (immortalRhs p t w) (Set.Ici 0) t := by
  sorry

/-- Theorem 3. Marked founder families use the same equations with no marked births. -/
theorem marked_factorization {A T : Type} [Fintype A] [DecidableEq A]
    [Fintype T] [DecidableEq T] (p : Params A) (valid : p.Valid)
    (t : ℝ) (nonneg : 0 ≤ t) (x y : Word (A × Option T)) :
    wordProbability (markedParams p) true t x y =
      convolveAll (immortal (markedParams p) t ::
        x.map (fun a => mortal (markedParams p) a t)) y := by
  sorry

/-- Theorem 3. Convolution uses only the coefficients indexed by substrings. -/
theorem convolution_local {A : Type} (w : Word A) (f g f' g' : Series A)
    (hf : ∀ u, Contains w u → f u = f' u) (hg : ∀ u, Contains w u → g u = g' u) :
    convolution f g w = convolution f' g' w := by
  sorry

/-- Theorem 4. The law of the traced, ordered alignment is a probability measure. -/
theorem tree_normalized {A : Type} [Fintype A] [DecidableEq A]
    (tree : Tree A) (valid : tree.Valid) :
    (∀ target, 0 ≤ treeProbability tree target) ∧
    (∑' target, treeProbability tree target) = 1 := by
  sorry

/-- Theorem 4. Finite history enumeration plus its explicit omission bound. -/
theorem finite_tree_certificate {A : Type} [Fintype A] [DecidableEq A]
    (tree : Tree A) (valid : tree.Valid) (rootCap cap : ℕ) (caps : rootCap ≤ cap)
    (counts : ℕ → ℕ) (target : Alignment A) :
    finiteTreeProbability tree rootCap cap counts target ≤ treeProbability tree target ∧
    treeProbability tree target ≤ finiteTreeProbability tree rootCap cap counts target +
      omissionBound tree rootCap cap counts := by
  sorry

end Rates
