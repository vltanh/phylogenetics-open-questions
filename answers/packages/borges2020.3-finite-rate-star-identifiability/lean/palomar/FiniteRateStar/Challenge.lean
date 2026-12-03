module

public import Mathlib

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace FiniteRateStar

abbrev State := Fin 4

structure Generator where
  q : Matrix State State ℝ
  pi : State → ℝ

def Generator.valid (g : Generator) : Prop :=
  (∀ i, 0 < g.pi i) ∧ (∑ i, g.pi i) = 1 ∧
  (∀ i, (∑ j, g.q i j) = 0) ∧
  (∀ i j, i ≠ j → 0 ≤ g.q i j) ∧
  (∀ i j, g.pi i * g.q i j = g.pi j * g.q j i) ∧
  (∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < g.q a b) i j) ∧
  -(∑ i, g.pi i * g.q i i) = 1

def Generator.equalInput (g : Generator) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ i j, g.q i j = s * (g.pi j - if i = j then 1 else 0)

structure RateLaw (m : ℕ) where
  rate : Fin m → ℝ
  weight : Fin m → ℝ

noncomputable def RateLaw.active {m : ℕ} (w : RateLaw m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j => 0 < w.rate j

def RateLaw.valid {m : ℕ} (w : RateLaw m) (K : ℕ) : Prop :=
  (∀ j, 0 ≤ w.rate j ∧ 0 < w.weight j) ∧ Function.Injective w.rate ∧
  (∑ j, w.weight j) = 1 ∧
  1 ≤ w.active.card ∧ w.active.card ≤ K ∧
  (∑ j, w.weight j * w.rate j) = ∑ j ∈ w.active, w.weight j

noncomputable def RateLaw.mass {m : ℕ} (w : RateLaw m) (r : ℝ) : ℝ := by
  classical
  exact ∑ j : Fin m, if w.rate j = r then w.weight j else 0

noncomputable def transition (g : Generator) (r t : ℝ) : Matrix State State ℝ :=
  NormedSpace.exp ((r * t) • g.q)

/-- The full stationary rate-mixture law at the leaves of a star. -/
noncomputable def starLaw {n m : ℕ} (g : Generator) (w : RateLaw m)
    (t : Fin n → ℝ) (x : Fin n → State) : ℝ :=
  ∑ j : Fin m, w.weight j * ∑ s : State, g.pi s *
    ∏ i : Fin n, transition g (w.rate j) (t i) s (x i)

/-- Parent pointers encode a tree rooted at an internal vertex. -/
structure Tree (n v : ℕ) where
  root : Fin v
  parent : Fin v → Fin v
  leaf : Fin n ↪ Fin v
  length : Fin v → ℝ

def Tree.children {n v : ℕ} (t : Tree n v) (a : Fin v) : Finset (Fin v) :=
  Finset.univ.filter fun b => b ≠ a ∧ t.parent b = a

def Tree.valid {n v : ℕ} (t : Tree n v) : Prop :=
  t.parent t.root = t.root ∧
  (∀ a, ∃ j : ℕ, (t.parent^[j]) a = t.root) ∧
  3 ≤ (t.children t.root).card ∧
  (∀ a, (t.children a).card = 0 ↔ ∃ i, t.leaf i = a) ∧
  (∀ a, (t.children a).card ≠ 1) ∧
  ∀ a, a ≠ t.root → 0 < t.length a

def Tree.equalStar {n v : ℕ} (t : Tree n v) (d : ℝ) : Prop :=
  ∀ i, t.parent (t.leaf i) = t.root ∧ t.length (t.leaf i) = d

noncomputable def treeLaw {n v m : ℕ} (g : Generator) (w : RateLaw m)
    (t : Tree n v) (x : Fin n → State) : ℝ := by
  classical
  exact ∑ j : Fin m, w.weight j * ∑ h : Fin v → State,
    if (∀ i, h (t.leaf i) = x i) then g.pi (h t.root) *
      ∏ a ∈ Finset.univ.erase t.root,
        transition g (w.rate j) (t.length a) (h (t.parent a)) (h a)
    else 0

noncomputable def gammaDensity (a r : ℝ) : ℝ :=
  if 0 < r then Real.rpow a a / Real.Gamma a *
    Real.rpow r (a - 1) * Real.exp (-a * r) else 0

noncomputable def gammaFirstMass (a q : ℝ) : ℝ :=
  ∫ r in Set.Ioc 0 q, gammaDensity a r

noncomputable def gammaFirstMoment (a q : ℝ) : ℝ :=
  ∫ r in Set.Ioc 0 q, r * gammaDensity a r

end FiniteRateStar

namespace FiniteRateStarChallenge

open FiniteRateStar
open scoped BigOperators

/-- Theorem 1. All positive pendant lengths and finite rate laws on the star. -/
theorem arbitrary_star {n m m' K : ℕ} (hn : 4 * K + 2 ≤ n)
    (g g' : Generator) (hg : g.valid) (hg' : g'.valid)
    (w : RateLaw m) (w' : RateLaw m') (hw : w.valid K) (hw' : w'.valid K)
    (t t' : Fin n → ℝ) (ht : ∀ i, 0 < t i) (ht' : ∀ i, 0 < t' i)
    (heq : starLaw g w t = starLaw g' w' t') :
    g = g' ∧ t = t' ∧ w.mass = w'.mass := by
  sorry

/-- Theorem 2. A uniform star is recovered even among arbitrary tree competitors. -/
theorem uniform_star {n v m m' K : ℕ} (hn : 4 * K ≤ n)
    (g g' : Generator) (hg : g.valid) (hg' : g'.valid)
    (w : RateLaw m) (w' : RateLaw m') (hw : w.valid K) (hw' : w'.valid K)
    (d : ℝ) (hd : 0 < d) (t' : Tree n v) (ht' : t'.valid)
    (heq : starLaw g w (fun _ : Fin n => d) = treeLaw g' w' t') :
    g = g' ∧ t'.equalStar d ∧ w.mass = w'.mass := by
  sorry

/-- Theorem 3, upper bound. One skew mode supplies all the required moments. -/
theorem equal_input_upper {n v m m' K : ℕ} (hn : 2 * K + 1 ≤ n)
    (g g' : Generator) (hg : g.valid) (hg' : g'.valid) (hei : g.equalInput)
    (w : RateLaw m) (w' : RateLaw m') (hw : w.valid K) (hw' : w'.valid K)
    (d : ℝ) (hd : 0 < d) (t' : Tree n v) (ht' : t'.valid)
    (heq : starLaw g w (fun _ : Fin n => d) = treeLaw g' w' t') :
    g = g' ∧ t'.equalStar d ∧ w.mass = w'.mass := by
  sorry

/-- Theorem 3, lower bound. The alternating generalized Vandermonde kernel gives a collision. -/
theorem equal_input_lower (K : ℕ) (hK : 1 ≤ K)
    (g : Generator) (hg : g.valid) (hei : g.equalInput) :
    ∃ (w : RateLaw (K + 1)) (w' : RateLaw K) (d d' : ℝ),
      w.valid K ∧ w'.valid K ∧ 0 < d ∧ 0 < d' ∧
      w.mass ≠ w'.mass ∧
      starLaw g w (fun _ : Fin (2 * K) => d) =
        starLaw g w' (fun _ : Fin (2 * K) => d') := by
  sorry

/-- The first conditional-mean gamma bin is strictly increasing with shape. -/
theorem gamma_first_bin_strict (α β q q' u : ℝ) (hα : 0 < α) (h : α < β)
    (hq : 0 < q) (hq' : 0 < q') (hu : 0 < u ∧ u < 1)
    (ha : gammaFirstMass α q = u) (hb : gammaFirstMass β q' = u) :
    gammaFirstMoment α q < gammaFirstMoment β q' := by
  sorry

end FiniteRateStarChallenge
