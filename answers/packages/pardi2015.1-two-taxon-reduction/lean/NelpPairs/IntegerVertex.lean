import NelpPairs.Defs

namespace NelpPairs.Arith

open Finset Matrix Filter Topology

variable {ι : Type} [Fintype ι]

/-- Minimize the coordinate sum and take an extreme point of the optimal face. -/
private lemma vertex (S : Set (ι → ℝ)) (hS : IsClosed S) (hne : S.Nonempty)
    (hl : ∀ x ∈ S, ∀ i, 0 < x i) :
    ∃ x ∈ S, ∀ v, x + v ∈ S → x - v ∈ S → v = 0 := by
  let f (x : ι → ℝ) := ∑ i, x i
  have hf : Continuous f := continuous_finsetSum _ fun i _ => continuous_apply i
  obtain ⟨z, hz⟩ := hne
  let T := S ∩ {x | f x ≤ f z}
  have ht : IsCompact T := by
    apply (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ => f z)).of_isClosed_subset
      (hS.inter (isClosed_le hf continuous_const))
    intro x hx
    have hn : ∀ i, 0 ≤ x i := fun i => (hl x hx.1 i).le
    exact ⟨hn, fun i => (single_le_sum (fun j _ => hn j) (mem_univ i)).trans hx.2⟩
  obtain ⟨y, hy, hmin⟩ := ht.exists_isMinOn ⟨z, hz, le_refl (f z)⟩ hf.continuousOn
  have hmin' : ∀ u ∈ S, f y ≤ f u := by
    intro u hu
    rcases le_total (f u) (f z) with h | h
    · exact hmin ⟨hu, h⟩
    · exact le_trans hy.2 h
  let U := T ∩ {x | f x = f y}
  have hU : IsCompact U := ht.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨x, hx⟩ := hU.extremePoints_nonempty ⟨y, hy, rfl⟩
  refine ⟨x, hx.1.1.1, fun v h₁ h₂ => ?_⟩
  have he : f x = f y := hx.1.2
  have hs : f (x + v) + f (x - v) = f x + f x := by
    simp only [f, Pi.add_apply, Pi.sub_apply, sum_add_distrib, sum_sub_distrib]
    ring
  have h₁' := hmin' _ h₁
  have h₂' := hmin' _ h₂
  have memU : ∀ u ∈ S, f u = f y → u ∈ U := by
    intro u hu hue
    exact ⟨⟨hu, hue.le.trans hy.2⟩, hue⟩
  have hm := midpoint_mem_openSegment (𝕜 := ℝ) (x + v) (x - v)
  rw [midpoint_add_sub] at hm
  exact add_left_cancel (b := v) (c := 0)
    ((hx.2 (memU _ h₁ (by linarith)) (memU _ h₂ (by linarith)) hm).trans (add_zero x).symm)

variable {ρ : Type} (A : ρ → ι → ℝ) (b : ρ → ℝ)

private def feasible : Set (ι → ℝ) := {x | ∀ r, b r ≤ A r ⬝ᵥ x}

private lemma closed_feasible : IsClosed (feasible A b) := by
  rw [show feasible A b = ⋂ r, {x | b r ≤ A r ⬝ᵥ x} by ext; simp [feasible]]
  apply isClosed_iInter
  intro r
  apply isClosed_le continuous_const
  unfold dotProduct
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

/-- Every functional vanishing on the tight rows supplies a feasible direction
on both sides of the vertex. -/
private lemma tight_span [Finite ρ] (x : ι → ℝ) (hx : x ∈ feasible A b)
    (hext : ∀ v, x + v ∈ feasible A b → x - v ∈ feasible A b → v = 0) :
    Submodule.span ℝ {a | ∃ r, a = A r ∧ b r = A r ⬝ᵥ x} = ⊤ := by
  by_contra hn
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  let E := Pi.basisFun ℝ ι
  let v : ι → ℝ := fun i => f (E i)
  have hv (a : ι → ℝ) : a ⬝ᵥ v = f a := by
    have := congrArg f (E.sum_repr a)
    simpa only [dotProduct, v, map_sum, map_smul, E, Pi.basisFun_repr, smul_eq_mul] using this
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ feasible A b := by
    apply eventually_all.mpr
    intro r
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hv]
    rcases (hx r).eq_or_lt with h | h
    · have hr : f (A r) = 0 := hker (Submodule.subset_span ⟨r, rfl, h⟩)
      exact Eventually.of_forall fun t => by simp [hr, h]
    · have ht : ContinuousAt (fun t : ℝ => A r ⬝ᵥ x + t * f (A r)) 0 := by fun_prop
      exact (ht.tendsto.eventually_const_lt (by simpa using h)).mono (fun _ ht => ht.le)
  have hneg : ∀ᶠ t : ℝ in 𝓝 0, x - t • v ∈ feasible A b := by
    have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    simpa only [neg_smul, ← sub_eq_add_neg] using hn.eventually hsmall
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, ht, hp, hm⟩ := (ht.and ((hsmall.and hneg).filter_mono nhdsWithin_le_nhds)).exists
  have hv0 : v = 0 := (smul_eq_zero.mp (hext _ hp hm)).resolve_left ht.ne'
  exact hf (E.ext fun i => congrFun hv0 i)

/-- A vertex at which independent tight equations determine all coordinates. -/
lemma tight_basis [Finite ρ] [DecidableEq ι]
    (hne : ∃ x, ∀ r, b r ≤ A r ⬝ᵥ x)
    (hl : ∀ x, (∀ r, b r ≤ A r ⬝ᵥ x) → ∀ i, 0 < x i) :
    ∃ (x : ι → ℝ) (B : Matrix ι ι ℝ), (∀ r, b r ≤ A r ⬝ᵥ x) ∧ IsUnit B ∧
      ∀ i, ∃ r, B i = A r ∧ b r = A r ⬝ᵥ x := by
  obtain ⟨x, hx, hext⟩ := vertex (feasible A b) (closed_feasible A b) hne hl
  have hsp := tight_span A b x hx hext
  obtain ⟨t, ht, hs, hi⟩ := exists_linearIndependent ℝ {a | ∃ r, a = A r ∧ b r = A r ⬝ᵥ x}
  have hst : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : t → (ι → ℝ))) := by
    rw [Subtype.range_coe, hs, hsp]
  let B := Module.Basis.mk hi hst
  let e := B.indexEquiv (Pi.basisFun ℝ ι)
  refine ⟨x, Matrix.of (B.reindex e), hx, ?_, ?_⟩
  · rw [← linearIndependent_row_iff_isUnit, Matrix.row_of]
    exact (B.reindex e).linearIndependent
  · intro i
    change ∃ r, B.reindex e i = A r ∧ _
    rw [Module.Basis.reindex_apply]
    simp only [B, Module.Basis.mk_apply]
    exact ht (e.symm i).property

end NelpPairs.Arith
