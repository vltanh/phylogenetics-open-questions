module

public import CasterGTR.MixedLaw
public import CasterGTR.Multiplier

/-!
# Fitted scores on four taxa

Within each mode the reference affects every split through the same
positive divisor. It can only change the relative weights of modes.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Phylogenetics Wastral Caster Finset

namespace CasterGTR.Calibration.Mixed

variable {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α]
  (σ : SpeciesTree (Fin 4)) {ν : Measure Ω} {ρ : Ω → MSCRateField (Fin 4)}
  {Q : Matrix α α ℝ} {b : Module.Basis α ℝ (α → ℝ)} {f : α → ℝ}

/-- The mean attenuation of one substitution mode between a pair of taxa. -/
def factorAt (ν : Measure Ω) (ρ : Ω → MSCRateField (Fin 4)) (k : ℝ) (x y : Fin 4) :=
  ∫ ω, decay σ (ρ ω) k x y ∂ν

/-- Product of the pair correlations incident to the reference. -/
def denominator (ν : Measure Ω) (ρ : Ω → MSCRateField (Fin 4)) (k : ℝ) (r : Fin 4) :=
  ∏ x ∈ univ.erase r, factorAt σ ν ρ k r x

theorem denominator_pos (hρ : IsRateLaw ν ρ) {k : ℝ} (hk : 0 ≤ k) (r : Fin 4) :
    0 < denominator σ ν ρ k r :=
  prod_pos fun x _ => average_decay_pos σ hρ hk r x

theorem factorAt_symm (ν : Measure Ω) (ρ : Ω → MSCRateField (Fin 4))
    (k : ℝ) (x y : Fin 4) :
    factorAt σ ν ρ k x y = factorAt σ ν ρ k y x :=
  integral_congr_ae (ae_of_all _ fun _ => decay_symm σ k x y)

private def term (R : Fin 4 → Fin 4 → ℝ) (r x y : Fin 4) :=
  if x = r ∨ y = r then 0 else R x y / (R x r * R y r)

private theorem product_identity (R : Fin 4 → Fin 4 → ℝ)
    (hR : ∀ x y, 0 < R x y) (hs : ∀ x y, R x y = R y x)
    (r : Fin 4) {i j k l : Fin 4} (hd : [i, j, k, l].Nodup) :
    term R r i j + term R r k l = R i j * R k l / ∏ x ∈ univ.erase r, R r x := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hd
  obtain ⟨⟨hij, hik, hil⟩, ⟨hjk, hjl⟩, hkl⟩ := hd
  have hu : ({i, j, k, l} : Finset (Fin 4)) = univ :=
    eq_univ_of_card _ (by simp [hij, hik, hil, hjk, hjl, hkl])
  have hp : (∏ x ∈ univ.erase r, R r x) =
      ∏ x ∈ ({i, j, k, l} : Finset (Fin 4)), if x = r then 1 else R x r := by
    rw [hu, ← prod_erase univ (a := r) (f := fun x => if x = r then 1 else R x r) (by simp)]
    refine prod_congr rfl fun x hx => ?_
    rw [ite_eq_right (mem_erase.mp hx).1, hs r x]
  rw [hp]
  have hr : r = i ∨ r = j ∨ r = k ∨ r = l := by
    simpa using (show r ∈ ({i, j, k, l} : Finset (Fin 4)) by simp [hu])
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp [term, hij, hik, hil, hjk, hjl, hkl, Ne.symm hij, Ne.symm hik, Ne.symm hil,
      Ne.symm hjk, Ne.symm hjl, Ne.symm hkl]
  · rw [Multiplier.product_ratio _ _ _ _ (hR j r), hs r j]
    ac_rfl
  · rw [Multiplier.product_ratio _ _ _ _ (hR i r)]
    ac_rfl
  · rw [Multiplier.product_ratio _ _ _ _ (hR l r), hs r l]
    ac_rfl
  · rw [Multiplier.product_ratio _ _ _ _ (hR k r)]
    ac_rfl

private theorem value_formula (hρ : IsRateLaw ν ρ) (hQ : IsRateMatrix Q)
    (hm : ∀ i, Repeated.Mode Q (f i) (b i)) (r : Fin 4) {x y : Fin 4} (hxy : x ≠ y) :
    value (averageMatrix σ ν ρ Q) r x y = ∑ a, term (factorAt σ ν ρ (f a)) r x y := by
  by_cases hx : x = r
  · simp [hx, value, term]
  by_cases hy : y = r
  · simp [hy, value, term]
  have hp (i j : Fin 4) (a : α) := average_decay_pos σ hρ (decay_nonneg hQ hm a) i j
  simp only [value, term, hx, hy, hxy, or_self, ↓reduceIte, factorAt]
  exact ratio_eq (average_scales σ hρ hQ hm x r) (average_scales σ hρ hQ hm x y)
    (average_scales σ hρ hQ hm y r) (hp x r) (hp y r)

private theorem within_formula (hρ : IsRateLaw ν ρ) (hQ : IsRateMatrix Q)
    (hm : ∀ i, Repeated.Mode Q (f i) (b i)) (r : Fin 4) {x y : Fin 4} (hxy : x ≠ y) :
    within (value (averageMatrix σ ν ρ Q) r) x y = ∑ a, term (factorAt σ ν ρ (f a)) r x y := by
  rw [within, value_formula σ hρ hQ hm r hxy, value_formula σ hρ hQ hm r hxy.symm,
    ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun a _ => ?_
  simp only [term, factorAt_symm σ ν ρ (f a) y x, mul_comm (factorAt σ ν ρ (f a) y r),
    or_comm (a := y = r) (b := x = r)]
  ring

/-- When the reference is in the quartet, its incident pair in the
candidate split contributes zero. Multiplying the surviving ratio
by the missing incident factor gives a common denominator. Paper `lem:geometry`. -/
theorem quartet_ratio (hρ : IsRateLaw ν ρ) (hQ : IsRateMatrix Q)
    (hm : ∀ i, Repeated.Mode Q (f i) (b i)) (r : Fin 4)
    {q : QuartetTree (Fin 4)} {i j k l : Fin 4}
    (hq : q.val = {{i, j}, {k, l}}) (hd : [i, j, k, l].Nodup) :
    score (value (averageMatrix σ ν ρ Q) r) q =
      ∑ a, factorAt σ ν ρ (f a) i j * factorAt σ ν ρ (f a) k l /
        denominator σ ν ρ (f a) r := by
  have hs := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
  have hij : ({i, j} : Finset (Fin 4)) ∈ q.val := by simp [hq]
  have hkl : ({k, l} : Finset (Fin 4)) ∈ q.val := by simp [hq]
  rw [score, quartetWeight_eq (total_symmetric _) hij hkl hd, total]
  dsimp only [id]
  rw [within_formula σ hρ hQ hm r hs.1.1, within_formula σ hρ hQ hm r hs.2.2.1,
    ← sum_add_distrib]
  exact sum_congr rfl fun a _ => product_identity (factorAt σ ν ρ (f a))
    (average_decay_pos σ hρ (decay_nonneg hQ hm a)) (factorAt_symm σ ν ρ (f a)) r hd

end CasterGTR.Calibration.Mixed
