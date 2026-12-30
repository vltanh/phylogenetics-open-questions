module

public import ExtraTaxon.Moment

@[expose] public section

noncomputable section
open scoped BigOperators Classical

namespace ExtraTaxon

variable {X S : Type} [Fintype X] [Fintype S]

omit [Fintype S] in
theorem table_permute (e : X ≃ X) (φ ω : X → S) :
    frequencyTable (patternPerm e (Equiv.refl S) φ) (patternPerm e (Equiv.refl S) ω) =
      frequencyTable φ ω := by
  funext s t
  unfold frequencyTable
  exact Fintype.card_congr (Equiv.subtypeEquiv e.symm (fun _ => Iff.rfl))

theorem moment_permute (π : S → ℝ) (e : X ≃ X) (φ ω : X → S) :
    moment π (patternPerm e (Equiv.refl S) φ) (patternPerm e (Equiv.refl S) ω) =
      moment π φ ω := by
  simp only [moment,table_permute]

theorem aggregate_permute (π : S → ℝ) (χ ψ φ : X → S) (e : X ≃ X)
    (h : patternPerm e (Equiv.refl S) χ = χ) :
    aggregate π χ ψ (patternPerm e (Equiv.refl S) φ) = aggregate π χ ψ φ := by
  symm
  apply Finset.sum_equiv (patternPerm e (Equiv.refl S))
  · intro ω
    have hh := table_permute e χ ω
    rw [h] at hh
    simp [orbit,hh]
  · exact fun ω _ => (moment_permute π e φ ω).symm

theorem aggregate_mem (π : S → ℝ) (χ ψ : X → S) : aggregate π χ ψ ∈ modelSpace X π := by
  have he : aggregate π χ ψ = ∑ ω ∈ orbit χ ψ, ∑ P : Setoid X, law π P ω • law π P := by
    funext φ
    simp [aggregate,moment_eq,Finset.sum_apply,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun ω _ => Submodule.sum_mem _ fun P _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨P,rfl⟩)

theorem reduced_span (π : S → ℝ) (χ : X → S) :
    Submodule.span ℝ {q | q ∈ reducedColumns π χ} = Submodule.span ℝ (Set.range (aggregate π χ)) := by
  congr 1
  ext u
  simp [reducedColumns,Set.mem_range]

theorem reduced_permute (π : S → ℝ) (χ φ : X → S) (e : X ≃ X)
    (h : patternPerm e (Equiv.refl S) χ = χ) :
    reducedRow π χ (patternPerm e (Equiv.refl S) φ) = reducedRow π χ φ := by
  let σ := patternPerm e (Equiv.refl S)
  have he : unitPoint χ (σ φ) = unitPoint χ φ := by
    have hx : σ φ = χ ↔ φ = χ := by
      exact ⟨fun hh => σ.injective (hh.trans h.symm),fun hh => (congrArg σ hh).trans h⟩
    simp [unitPoint,hx]
  have hs := sweep_in_span (reducedColumns π χ) (unitPoint χ)
  rw [reduced_span] at hs
  have hh : ∀ u ∈ Submodule.span ℝ (Set.range (aggregate π χ)), u (σ φ) = u φ := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨ψ,rfl⟩
      exact aggregate_permute π χ ψ φ e h
    · rfl
    · intro u v _ _ hu hv
      simp [hu,hv]
    · intro c u _ hu
      simp [hu]
  have hr := hh _ hs
  rw [Pi.sub_apply,Pi.sub_apply,he] at hr
  exact sub_right_inj.mp hr

theorem orthogonal_moment (π : S → ℝ) (χ ψ : X → S) :
    ∑ φ, moment π φ ψ * reducedRow π χ φ = 0 := by
  let f (ω : X → S) := ∑ φ, moment π φ ω * reducedRow π χ φ
  have hc (ω : X → S) (h : ω ∈ orbit χ ψ) : f ω = f ψ := by
    obtain ⟨e,he,rfl⟩ := same_table χ ψ χ ω (Finset.mem_filter.mp h).2.symm
    symm
    apply Fintype.sum_equiv (patternPerm e (Equiv.refl S))
    intro φ
    rw [moment_permute,reduced_permute π χ φ e he]
  have hz : pairing (aggregate π χ ψ) (reducedRow π χ) = 0 := by
    apply sweep_orthogonal
    rw [reduced_span]
    exact Submodule.subset_span ⟨ψ,rfl⟩
  change ∑ φ, (∑ ω ∈ orbit χ ψ, moment π φ ω) * reducedRow π χ φ = 0 at hz
  simp_rw [Finset.sum_mul] at hz
  rw [Finset.sum_comm] at hz
  change ∑ ω ∈ orbit χ ψ, f ω = 0 at hz
  rw [Finset.sum_congr rfl hc,Finset.sum_const,nsmul_eq_mul] at hz
  have hn : (orbit χ ψ).card ≠ 0 := Finset.card_ne_zero.mpr ⟨ψ,by simp [orbit]⟩
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn)

theorem energy (π : S → ℝ) (x : (X → S) → ℝ) :
    ∑ P : Setoid X, (pairing (law π P) x)^2 =
      ∑ ψ, (∑ φ, moment π φ ψ * x φ) * x ψ := by
  simp only [pairing, LinearMap.coe_mk,AddHom.coe_mk,moment_eq,pow_two,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro φ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ψ _
  apply Finset.sum_congr rfl
  intro P _
  ring

/-- `thm:reduced` A sweep of orbit sums computes the residual on a unit pattern. -/
theorem reduced_equations (π : S → ℝ) (χ : X → S) :
    equations X π (unitPoint χ) = reducedRow π χ := by
  apply equations_unique
  · have hs := sweep_in_span (reducedColumns π χ) (unitPoint χ)
    rw [reduced_span] at hs
    refine Submodule.span_le.mpr ?_ hs
    rintro _ ⟨ψ,rfl⟩
    exact aggregate_mem π χ ψ
  · have h := energy π (reducedRow π χ)
    simp only [orthogonal_moment,zero_mul,Finset.sum_const_zero] at h
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun P _ => sq_nonneg _)).mp h
    intro u hu
    rw [pairing_comm]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨P,rfl⟩
      rw [pairing_comm]
      exact sq_eq_zero_iff.mp (he P (Finset.mem_univ P))
    · exact map_zero _
    · intro u v _ _ hu hv
      rw [map_add,hu,hv,add_zero]
    · intro c u _ hu
      rw [map_smul,hu,smul_zero]

/-- `thm:reduced` The orbit sweep evaluates every coefficient of a chosen row. -/
theorem entry_reduced (π : S → ℝ) (χ ψ : X → S) :
    entry π χ ψ = reducedRow π χ ψ := by
  rw [entry_symmetry,entry,reduced_equations]

end ExtraTaxon
