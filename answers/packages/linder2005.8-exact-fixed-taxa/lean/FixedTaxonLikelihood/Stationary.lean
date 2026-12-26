module
public import FixedTaxonLikelihood.Calculus
public import FixedTaxonLikelihood.ArcDefs

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihoodProof

lemma face_cube {d : ℕ} {x : Parameters d} {tag : Fin d → Coord}
    (h : x ∈ face tag) : x ∈ cube d := by
  intro i
  have hx := h i
  cases hc : tag i <;> simp only [hc] at hx
  · simp [hx]
  · simp [hx]
  · exact Set.Ioo_subset_Icc_self hx

lemma face_choice {d : ℕ} {x : Parameters d} (h : x ∈ cube d) :
    ∃ tag, x ∈ face tag := by
  refine ⟨fun i => if x i = 0 then .lower else if x i = 1 then .upper else .free, ?_⟩
  intro i
  by_cases h0 : x i = 0
  · simp [h0]
  by_cases h1 : x i = 1
  · simp [h1]
  simp only [h0, h1, ite_false]
  exact ⟨lt_of_le_of_ne (h i).1 (Ne.symm h0), lt_of_le_of_ne (h i).2 h1⟩

lemma face_finite {d : ℕ} {x : Parameters d} {tag : Fin d → Coord}
    (h : x ∈ face tag) : (∀ i, 0 < x i) ↔ ∀ i, tag i ≠ .lower := by
  constructor
  · intro hpos i hi
    have hx := h i
    simp only [hi] at hx
    exact (hpos i).ne' hx
  · intro ht i
    have hx := h i
    cases hi : tag i <;> simp only [hi] at hx
    · exact False.elim (ht i hi)
    · simp [hx]
    · exact hx.1

lemma face_interior {d : ℕ} {x : Parameters d} {tag : Fin d → Coord}
    (h : x ∈ face tag) : x ∈ interiorCube d ↔ ∀ i, tag i = .free := by
  constructor
  · intro hpos i
    have hx := h i
    cases hi : tag i <;> simp only [hi] at hx
    · exact False.elim ((hpos i).1.ne' hx)
    · exact False.elim ((hpos i).2.ne hx)
    · rfl
  · intro ht i
    have hx := h i
    simp only [ht] at hx
    exact hx

lemma exists_maximum {d m : ℕ} (p : Factors d m) (c : Counts m) :
    ∃ x ∈ cube d, ∀ y ∈ cube d, likelihood p c y ≤ likelihood p c x := by
  have hc : IsCompact (cube d) := isCompact_pi_infinite (fun i => isCompact_Icc)
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩
    (continuous_likelihood p c).continuousOn
  exact ⟨x, hx, fun _ h => hm h⟩

lemma free_derivative {d m : ℕ} (p : Factors d m) (c : Counts m)
    (x : Parameters d) (hx : x ∈ cube d)
    (best : ∀ y ∈ cube d, likelihood p c y ≤ likelihood p c x)
    (pos : ∀ s, 0 < probability p x s)
    (i : Fin d) (hi : x i ∈ Set.Ioo 0 1) : cleared p c x i = 0 := by
  have hu : Continuous (Function.update x i) :=
    (continuous_update (A := fun _ : Fin d => ℝ) i).comp ((continuous_const (y := x)).prodMk continuous_id)
  have hpos : ∀ᶠ t in 𝓝 (x i), ∀ s, 0 < probability p (Function.update x i t) s := by
    refine eventually_all.mpr fun s => ?_
    have hc : Continuous (fun t => probability p (Function.update x i t) s) :=
      (continuous_polynomial (p s)).comp hu
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using pos s))
  have hmax : IsLocalMax (fun t => logLikelihood p c (Function.update x i t)) (x i) := by
    filter_upwards [hpos, isOpen_Ioo.eventually_mem hi] with t ht hit
    have hm : Function.update x i t ∈ cube d := by
      intro j
      by_cases he : j = i
      · subst j; simpa using Set.Ioo_subset_Icc_self hit
      · rw [Function.update_of_ne he]; exact hx j
    simp only [Function.update_eq_self]
    rw [← log_sum _ _ _ ht, ← log_sum _ _ _ pos]
    exact Real.log_le_log (likelihood_pos p c _ ht) (best _ hm)
  have h := hmax.hasDerivAt_eq_zero (cleared_log_derivative p c x i pos)
  exact (div_eq_zero_iff.mp h).resolve_right (prod_pos fun s _ => pos s).ne'

/-- `lem:score` Every cube maximizer has positive observed factors and a stationary face. -/
theorem cube_maximum_stationary {d m : ℕ} (p : Factors d m) (c : Counts m)
    (observed : ∀ s, 0 < c s)
    (nonnegative : ∀ x ∈ cube d, ∀ s, 0 ≤ probability p x s)
    (x₀ : Parameters d) (hx₀ : x₀ ∈ cube d)
    (positive : ∀ s, 0 < probability p x₀ s)
    (x : Parameters d) (hx : x ∈ cube d)
    (best : ∀ y ∈ cube d, likelihood p c y ≤ likelihood p c x) :
    ∃ tag, x ∈ stationary p c tag := by
  have hl := lt_of_lt_of_le (likelihood_pos p c x₀ positive) (best _ hx₀)
  have pos (s) : 0 < probability p x s := by
    refine lt_of_le_of_ne (nonnegative x hx s) fun he => hl.ne ?_
    have hz : probability p x s ^ c s = 0 := by rw [← he, zero_pow (observed s).ne']
    exact (prod_eq_zero (mem_univ s) hz).symm
  obtain ⟨tag,ht⟩ := face_choice hx
  refine ⟨tag,ht,pos,fun i hi => free_derivative p c x hx best pos i ?_⟩
  have h := ht i
  simp only [hi] at h
  exact h

end FixedTaxonLikelihoodProof
