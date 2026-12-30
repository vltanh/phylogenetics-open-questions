module
public import AlignmentMargins.Sampling

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

open ProbabilityTheory MeasureTheory

/-- `thm:failure` Almost sure regularity of site means and disjoint block frequencies. -/
lemma iid_reference_regular {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n q : ℕ} (hq : 2 ≤ q) (M : Model n)
    (stream : ℕ → Ω → Fin n → Fin q)
    (hobs : ∀ k x, MeasurableSet {ω | stream k ω = x})
    (hiid : ∀ (m : ℕ) (data : Fin m → Fin n → Fin q),
      μ {ω | ∀ i : Fin m, stream i.val ω = data i} =
        ENNReal.ofReal (∏ i : Fin m, siteMass M (data i))) :
    ∀ᵐ ω ∂μ, regular M (fun k => stream k ω) := by
  obtain ⟨hp,hi⟩ := stream_law μ hq M stream hobs hiid
  have hind (i j : ℕ) (h : i ≠ j) : IndepFun (stream i) (stream j) μ :=
    (hi (i+j+1)).indepFun (i := ⟨i,by omega⟩) (j := ⟨j,by omega⟩) (by simpa using h)
  let ν := (sitePMF hq M).toMeasure
  let B := fun k ω => (stream (2*k) ω,stream (2*k+1) ω)
  have hb (k : ℕ) : MeasurePreserving (B k) μ (ν.prod ν) := by
    refine ⟨(hp (2*k)).measurable.prodMk (hp (2*k+1)).measurable,?_⟩
    have h := (indepFun_iff_map_prod_eq_prod_map_map
      (hp (2*k)).measurable.aemeasurable (hp (2*k+1)).measurable.aemeasurable).mp
      (hind (2*k) (2*k+1) (by omega))
    rwa [(hp _).map_eq,(hp _).map_eq] at h
  have hindb (i j : ℕ) (h : i ≠ j) : IndepFun (B i) (B j) μ :=
    (hi (2*(i+j+1))).indepFun_prodMk_prodMk (fun k => (hp k.val).measurable)
      ⟨2*i,by omega⟩ ⟨2*i+1,by omega⟩ ⟨2*j,by omega⟩ ⟨2*j+1,by omega⟩
      (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
  unfold regular
  apply Filter.Eventually.and
  · refine ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ?_))
    have hs := strong_finite μ ν stream hp hind (fun s => score (s i) (s j))
    dsimp [ν] at hs
    rw [site_integral,pair_moment hq] at hs
    filter_upwards [hs] with ω h
    exact h.comp (show Tendsto (fun m : ℕ => 2*m) atTop atTop from
      tendsto_atTop_mono (f := id) (by intro m; dsimp; omega) tendsto_id)
  · refine ae_all_iff.mpr (fun x => ae_all_iff.mpr (fun y => ?_))
    let f := fun z : (Fin n → Fin q) × (Fin n → Fin q) =>
      if z = (x,y) then (1 : ℝ) else 0
    have hv : (∫ z, f z ∂ν.prod ν) = siteMass M x * siteMass M y := by
      rw [integral_fintype Integrable.of_finite,sum_eq_single (x,y)]
      · have he : ({(x,y)} : Set ((Fin n → Fin q) × (Fin n → Fin q))) = {x} ×ˢ {y} := by
          ext z
          simp [Prod.ext_iff]
        rw [Measure.real_def,he,Measure.prod_prod]
        simp only [ν,site_atom,ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (model_nonneg hq M _),smul_eq_mul,f,ite_true,mul_one]
      · intro z _ hz
        simp [f,hz]
      · simp
    have h := strong_finite μ (ν.prod ν) B hb hindb f
    rw [hv] at h
    unfold frequency
    simpa only [f,B,Prod.mk.injEq,sum_boole] using h

end AlignmentMarginsProof
