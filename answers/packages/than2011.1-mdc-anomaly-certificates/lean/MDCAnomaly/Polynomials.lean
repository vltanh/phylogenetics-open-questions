module

public import MDCAnomaly.Defs

@[expose] public section
namespace MDCAnomaly
open MDCAnomaly.Tree polynomialMap

private theorem constant (n : ℕ) : polynomialMap (fun _ => (n : ℝ)) := by
  simpa using rat (n : ℚ)

private theorem zero : polynomialMap (fun _ => 0) := by simpa using rat 0

private theorem ipow (k r : ℕ) : polynomialMap (fun q => q k ^ r) := by
  induction r with
  | zero => simpa using rat 1
  | succ n ih => simpa only [pow_succ] using times ih (var k)

private theorem integrate (m : ℕ) (F : (ℕ → ℝ) → ℕ → ℝ)
    (h : ∀ i, polynomialMap (fun q => F q i)) :
    polynomialMap (fun q => ∑ i ∈ Finset.range m, F q i) := by
  induction m with
  | zero => simpa using zero
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact plus ih (h n)

private theorem rational_factor (k r i : ℕ) :
    ∃ a : ℚ, (a : ℝ) =
      (∏ j ∈ (Finset.range (r + 1)).erase i, ((rate (k-j) : ℝ) - rate (k-i)))⁻¹ := by
  refine ⟨(∏ j ∈ (Finset.range (r + 1)).erase i, ((rate (k-j) : ℚ) - rate (k-i)))⁻¹, ?_⟩
  rw [Rat.cast_inv, ← Rat.coe_castHom, map_prod]
  simp

theorem mass_polynomial (k r A : ℕ) : polynomialMap (fun q => mass k r (q A)) := by
  unfold mass
  apply integrate
  intro i
  simp only [div_eq_mul_inv]
  obtain ⟨a, ha⟩ := rational_factor k r i
  rw [← ha]
  exact times (ipow A _) (rat a)

private theorem fixed_form (x : Tree) (f : Forest) (F : (ℕ → ℝ) → Forest → ℝ)
    (h : ∀ g, polynomialMap (fun q => F q g)) :
    polynomialMap (fun q => fixedPair x f (F q)) := by
  induction f generalizing F with
  | nil => exact zero
  | cons y ys ih =>
    simp only [fixedPair]
    exact plus (h _) (ih (fun q t => F q (y :: t)) (fun _ => h _))

private theorem pair_form (f : Forest) (F : (ℕ → ℝ) → Forest → ℝ)
    (h : ∀ g, polynomialMap (fun q => F q g)) :
    polynomialMap (fun q => pairSum f (F q)) := by
  induction f generalizing F with
  | nil => exact zero
  | cons y ys ih =>
    simp only [pairSum]
    exact plus (fixed_form y ys _ h) (ih (fun q t => F q (y :: t)) (fun _ => h _))

private theorem path_form (r : ℕ) (f : Forest) (F : (ℕ → ℝ) → Forest → ℝ)
    (h : ∀ g, polynomialMap (fun q => F q g)) :
    polynomialMap (fun q => paths r f (F q)) := by
  induction r generalizing f with
  | zero => exact h f
  | succ n ih =>
    simp only [paths]
    exact pair_form f (fun q g => paths n g (F q)) ih

private theorem branch_form (A : ℕ) (f : Forest) (F : (ℕ → ℝ) → Forest → ℝ)
    (h : ∀ g, polynomialMap (fun q => F q g)) :
    polynomialMap (fun q => branch (q A) f (F q)) := by
  unfold branch
  apply integrate
  intro i
  exact times (mass_polynomial _ _ _) (path_form i _ _ h)

theorem walk_polynomial (s : Tree) (F : (ℕ → ℝ) → Forest → ℝ)
    (h : ∀ g, polynomialMap (fun q => F q g)) :
    polynomialMap (fun q => walk q s (F q)) := by
  induction s generalizing F with
  | leaf i => exact h _
  | fork a b ih jh =>
    simp only [walk]
    refine ih (fun q f => walk q b fun g => branch (q (mask (fork a b))) (f ++ g) (F q)) ?_
    intro f
    exact jh (fun q g => branch (q (mask (fork a b))) (f ++ g) (F q)) fun g =>
      branch_form _ _ _ h

theorem expected_polynomial (s t : Tree) : polynomialMap (fun q => expected q s t) := by
  unfold expected
  apply walk_polynomial
  intro g
  induction internalMasks t with
  | nil => exact zero
  | cons a b ih =>
    simp only [List.map_cons, List.sum_cons]
    exact plus (constant _) ih

theorem contrast_polynomial (s t : Tree) : polynomialMap (contrast s t) := by
  have hn : polynomialMap (fun _ => (-1 : ℝ)) := by simpa using rat (-1)
  have h := plus (expected_polynomial s t) (times hn (expected_polynomial s s))
  change polynomialMap (fun q => expected q s t - expected q s s)
  simpa [sub_eq_add_neg] using h

end MDCAnomaly
