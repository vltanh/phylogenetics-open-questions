module
public import FixedTaxonLikelihood.Calculus
public import FixedTaxonLikelihood.ArcDefs

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihoodProof

lemma velocity_zero {d : ℕ} {tag : Fin d → Coord}
    (γ : ℝ → Parameters d) (hf : ∀ t ∈ Set.Icc 0 1, γ t ∈ face tag)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (i : Fin d)
    (hd : DifferentiableAt ℝ (fun u => γ u i) t)
    (hi : tag i ≠ .free) : deriv (fun u => γ u i) t = 0 := by
  have he : (fun u => γ u i) =ᶠ[𝓝 t] fun _ => γ t i := by
    filter_upwards [isOpen_Ioo.eventually_mem ht] with u hu
    have hx := hf u (Set.Ioo_subset_Icc_self hu) i
    have hy := hf t (Set.Ioo_subset_Icc_self ht) i
    cases hh : tag i <;> simp only [hh] at hx hy
    · exact hx.trans hy.symm
    · exact hx.trans hy.symm
    · contradiction
  exact hd.hasDerivAt.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

lemma arc_constant {d m : ℕ} (p : Factors d m) (c : Counts m)
    (tag : Fin d → Coord) {x y : Parameters d} (h : Arc (stationary p c tag) x y) :
    likelihood p c x = likelihood p c y := by
  obtain ⟨γ, rfl, rfl, hc, hs, hd⟩ := h
  let f := fun t => Real.log (likelihood p c (γ t))
  have hp (t) (ht : t ∈ Set.Icc 0 1) := likelihood_pos p c (γ t) (hs t ht).2.1
  have hfc : ContinuousOn f (Set.Icc 0 1) :=
    ((continuous_likelihood p c).comp_continuousOn hc).log (fun t ht => (hp t ht).ne')
  have hf (t) (ht : t ∈ Set.Ioo 0 1) : HasDerivAt f 0 t := by
    let v : Parameters d := fun i => deriv (fun u => γ u i) t
    have ht' := Set.Ioo_subset_Icc_self ht
    have hder := log_path_derivative p c γ v t (fun i => (hd t ht i).hasDerivAt) (hs t ht').2.1
    have hzero : (∑ i, v i * cleared p c (γ t) i) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : tag i = .free
      · rw [(hs t ht').2.2 i hi, mul_zero]
      have hvi : v i = 0 :=
        velocity_zero γ (tag := tag) (fun z hz => (hs z hz).1) ht i (hd t ht i) hi
      rw [hvi, zero_mul]
    rw [hzero, zero_div] at hder
    refine hder.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.eventually_mem ht] with u hu
    exact log_sum p c (γ u) (hs u (Set.Ioo_subset_Icc_self hu)).2.1
  obtain ⟨u, _, hu⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) zero_lt_one hfc hf
  apply Real.log_injOn_pos (hp 0 (Set.left_mem_Icc.mpr zero_le_one))
    (hp 1 (Set.right_mem_Icc.mpr zero_le_one))
  exact (sub_eq_zero.mp (by simpa using hu.symm : f 1 - f 0 = 0)).symm

/-- `lem:score` The stationary score is constant along finite piecewise differentiable paths. -/
theorem stationary_constancy {d m : ℕ} (p : Factors d m) (c : Counts m)
    (tag : Fin d → Coord) (x y : Parameters d)
    (h : Relation.ReflTransGen (Arc (stationary p c tag)) x y) :
    likelihood p c x = likelihood p c y := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (arc_constant p c tag step)

end FixedTaxonLikelihoodProof
