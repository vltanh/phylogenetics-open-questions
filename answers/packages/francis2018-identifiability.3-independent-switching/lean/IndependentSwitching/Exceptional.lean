module

public import IndependentSwitching.Elimination
public import IndependentSwitching.Rational

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

open Polynomial

variable {S T I : Type*} [Fintype S] [Fintype T] [Nonempty S] [Nonempty T]
  (F : I → S → ℕ) (G : I → T → ℕ) (i j : I) {a b : ℕ}

theorem fixed_cross_parameter {c : ℕ} (hc : 0 < c) (hi : ∀ s, F i s = a)
    (he : ∀ t, G i t = c) {x y : ℝ} (h : matchPairs F G x y) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = t^c ∧ y = t^a := by
  obtain ⟨t, ht, h1, ht'⟩ := fidelity_root h.1 h.2.1 hc
  have eq := h.2.2.2.2 i
  rw [pathValue_fixed _ hi, pathValue_fixed _ he, ← ht', ← pow_mul, Nat.mul_comm, pow_mul] at eq
  exact ⟨t, ht, h1, ht'.symm, (pow_left_inj₀ h.2.2.1.le (pow_pos ht _).le hc.ne').mp eq.symm⟩

theorem fixed_cross_difference {c : ℕ} (hc : 0 < c) (hi : ∀ s, F i s = a)
    (he : ∀ t, G i t = c) (hcal : calibrates F G) {x y : ℝ} (h : matchPairs F G x y) :
    ∃ k : I, pathPoly (F k) c ≠ pathPoly (G k) a := by
  obtain ⟨t, _, _, ht, ht'⟩ := fixed_cross_parameter F G i hc hi he h
  by_contra! hpoly
  apply hcal x y h.1 h.2.1 h.2.2.1 h.2.2.2.1
  intro k f
  rw [ht, ht']
  exact pathPoly_distribution _ _ (hpoly k) _ _

/-- `thm:exceptions` A rational polynomial certificate covers every cross match under calibration. -/
theorem exception_certificate (hb : 0 < b) (hi : ∀ s, F i s = a)
    (hj : ∀ t, G j t = b) (he : ∀ t, 0 < G i t) (hcal : calibrates F G) :
    ∃ (r : ℕ) (P : Polynomial ℝ), 0 < r ∧ P ≠ 0 ∧
      (∃ Q : Polynomial ℚ, Polynomial.map (algebraMap ℚ ℝ) Q = P) ∧
      ∀ x y : ℝ, matchPairs F G x y → ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = t^r ∧ P.eval t = 0 := by
  by_cases h : ∃ x y, matchPairs F G x y
  case neg => exact ⟨1, 1, Nat.one_pos, one_ne_zero, rationalPolys.one_mem,
    fun x y h' => (h ⟨x, y, h'⟩).elim⟩
  obtain ⟨x, y, hxy⟩ := h
  by_cases hc : ∃ c, ∀ t, G i t = c
  · obtain ⟨c, hc⟩ := hc
    obtain ⟨u⟩ := ‹Nonempty T›
    have hcpos : 0 < c := (he u).trans_eq (hc u)
    obtain ⟨k, hdiff⟩ := fixed_cross_difference F G i hcpos hi hc hcal hxy
    refine ⟨c, pathPoly (F k) c - pathPoly (G k) a, hcpos, sub_ne_zero.mpr hdiff,
      rationalPolys.sub_mem (rational_path _ _) (rational_path _ _), ?_⟩
    intro x' y' h'
    obtain ⟨t, ht, h1, ht', ht''⟩ := fixed_cross_parameter F G i hcpos hi hc h'
    refine ⟨t, ht, h1, ht', ?_⟩
    rw [eval_sub, pathPoly_eval, pathPoly_eval, ← ht', ← ht'', sub_eq_zero]
    exact h'.2.2.2.2 k
  · let n := b + Finset.univ.sup (G i)
    have hen (t : T) : b + G i t ≤ n := Nat.add_le_add_left
      (Finset.le_sup (Finset.mem_univ t)) _
    have cross {x y : ℝ} (h : matchPairs F G x y) :
        x^a = pathValue (G i) y ∧ y^b = pathValue (F j) x :=
      ⟨(pathValue_fixed _ hi x).symm.trans (h.2.2.2.2 i),
        (pathValue_fixed _ hj y).symm.trans (h.2.2.2.2 j).symm⟩
    refine ⟨1, (eliminationMatrix a b n (F j) (G i)).det, Nat.one_pos,
      nonconstant_elimination a _ _ hb hen hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2.1
        (cross hxy).1 (cross hxy).2 hc, rational_elimination _ _ _ _ _, ?_⟩
    exact fun x' y' h' => ⟨x', h'.1, h'.2.1, (pow_one _).symm,
      power_solution a _ _ hb (Nat.le_add_right _ _) hen (cross h').1 (cross h').2⟩

/-- `thm:exceptions` The projected collision set is finite and algebraic. -/
theorem algebraic_exceptions (hb : 0 < b) (hi : ∀ s, F i s = a)
    (hj : ∀ t, G j t = b) (he : ∀ t, 0 < G i t) (hcal : calibrates F G) :
    {x : ℝ | ∃ y, matchPairs F G x y}.Finite ∧
      ∀ x y : ℝ, matchPairs F G x y → IsAlgebraic ℚ x := by
  obtain ⟨r, P, _, hp, hq, hz⟩ := exception_certificate F G i j hb hi hj he hcal
  constructor
  · apply ((finite_setOfPred_isRoot hp).image (fun t : ℝ => t^r)).subset
    rintro x ⟨y, hm⟩
    obtain ⟨t, _, _, ht, h⟩ := hz x y hm
    exact ⟨t, h, ht.symm⟩
  · intro x y hm
    obtain ⟨t, _, _, ht, h⟩ := hz x y hm
    rw [ht]
    exact (algebraic_root hq hp h).pow _

end IndependentSwitching
