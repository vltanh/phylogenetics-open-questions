module

public import ExtraTaxon.Perpendicular
public import ExtraTaxon.Masks

@[expose] public section

noncomputable section
open scoped BigOperators Classical

namespace ExtraTaxon

variable {X S : Type} [Fintype X] [Fintype S]

omit [Fintype S] in
theorem columns_span (X : Type) [Fintype X] (π : S → ℝ) :
    Submodule.span ℝ {q | q ∈ columns X π} = modelSpace X π := by
  unfold modelSpace
  congr 1
  ext u
  simp [columns, Set.mem_range]

/-- `thm:projection` The decomposition splits the fit and the orthogonal residual. -/
theorem projection_properties (π : S → ℝ) (x : (X → S) → ℝ) :
    fitted π x ∈ modelSpace X π ∧
      ∀ y ∈ modelSpace X π, pairing y (equations X π x) = 0 := by
  rw [← columns_span]
  exact ⟨sweep_in_span _ _,sweep_orthogonal _ _⟩

theorem equations_unique (π : S → ℝ) (x y : (X → S) → ℝ)
    (h : x-y ∈ modelSpace X π)
    (k : ∀ u ∈ modelSpace X π, pairing u y = 0) :
    equations X π x = y := by
  obtain ⟨a,b⟩ := projection_properties π x
  exact residual_unique _ x _ y a h b k

/-- `thm:projection` Vanishing residual characterizes membership in the model span. -/
theorem equations_zero (π : S → ℝ) (x : (X → S) → ℝ) :
    equations X π x = 0 ↔ x ∈ modelSpace X π := by
  constructor
  · intro h
    simpa [fitted,h] using (projection_properties π x).1
  · intro h
    exact equations_unique π x _ (by simpa using h) (fun _ _ => map_zero _)

/-- `thm:projection` The residual map is a projection. -/
theorem equations_idempotent (π : S → ℝ) (x : (X → S) → ℝ) :
    equations X π (equations X π x) = equations X π x := by
  exact equations_unique π _ _ (by rw [sub_self]; exact Submodule.zero_mem _)
    (projection_properties π x).2

/-- `thm:complete` Every coordinate of the residual is a model invariant. -/
theorem equations_coordinate (π : S → ℝ) (χ : X → S) :
    modelTest π ((LinearMap.proj χ).comp (equations X π)) := by
  rw [test_iff]
  intro P
  have hm : law π P ∈ modelSpace X π := Submodule.subset_span ⟨P,rfl⟩
  rw [LinearMap.comp_apply,(equations_zero π _).mpr hm,map_zero]

/-- `thm:complete` A linear test is a model invariant exactly when it factors through the residual by restriction. -/
theorem complete_system (π : S → ℝ) (L : ((X → S) → ℝ) →ₗ[ℝ] ℝ) :
    modelTest π L ↔ L = L.comp (equations X π) := by
  rw [test_iff]
  constructor
  · intro h
    have hm : modelSpace X π ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨P,rfl⟩
      exact h P
    apply LinearMap.ext
    intro x
    have a := LinearMap.mem_ker.mp (hm (projection_properties π x).1)
    rw [fitted,map_sub] at a
    exact sub_eq_zero.mp a
  · intro h P
    have he : equations X π (law π P) = 0 :=
      (equations_zero π _).mpr (Submodule.subset_span ⟨P,rfl⟩)
    conv => lhs; rw [h]
    rw [LinearMap.comp_apply,he,map_zero]

/-- `thm:complete` The values on unit patterns give explicit expansion coefficients. -/
theorem complete_expansion (π : S → ℝ) (L : ((X → S) → ℝ) →ₗ[ℝ] ℝ) (h : modelTest π L)
    (x : (X → S) → ℝ) :
    L x = ∑ χ, L (unitPoint χ) * equations X π x χ := by
  have e := congrArg (fun A : ((X → S) → ℝ) →ₗ[ℝ] ℝ => A x) ((complete_system π L).mp h)
  exact e.trans (linear_expand L _)

/-- `thm:projection` Interchanging the two patterns preserves every entry. -/
theorem entry_symmetry (π : S → ℝ) (χ ψ : X → S) : entry π χ ψ = entry π ψ χ := by
  have h := sweep_symmetric (columns X π) (unitPoint χ) (unitPoint ψ)
  simpa [pairing,unitPoint,entry,equations] using h

/-- `thm:projection` The entry matrix evaluates the projection. -/
theorem equations_apply (π : S → ℝ) (x : (X → S) → ℝ) (χ : X → S) :
    equations X π x χ = ∑ ψ, entry π χ ψ * x ψ := by
  simp only [entry_symmetry π χ]
  exact sweep_entry _ _ _

/-- `thm:distance` Squared distance to any span element splits into orthogonal contributions. -/
theorem pythagoras (π : S → ℝ) (x y : (X → S) → ℝ) (h : y ∈ modelSpace X π) :
    pairing (x-y) (x-y) =
      pairing (equations X π x) (equations X π x) +
        pairing (fitted π x - y) (fitted π x - y) := by
  let z := fitted π x-y
  let r := equations X π x
  obtain ⟨ha,hb⟩ := projection_properties π x
  have hr : pairing z r = 0 := hb z ((modelSpace X π).sub_mem ha h)
  have hx : x-y = r+z := by simp [r,z,fitted,← add_sub_assoc]
  rw [hx,map_add,pairing_comm _ r,pairing_comm _ z,map_add,map_add,hr,pairing_comm r z,hr,
    add_zero,zero_add]

/-- `thm:distance` The fitted vector uniquely minimizes squared distance in the span. -/
theorem closest_fit (π : S → ℝ) (x y : (X → S) → ℝ) (h : y ∈ modelSpace X π) :
    pairing (equations X π x) (equations X π x) ≤ pairing (x-y) (x-y) ∧
    (pairing (equations X π x) (equations X π x) = pairing (x-y) (x-y) ↔
      fitted π x = y) := by
  rw [pythagoras π x y h]
  exact ⟨le_add_of_nonneg_right (pairing_nonnegative _),
    by rw [eq_comm,add_eq_left,pairing_zero,sub_eq_zero]⟩

/-- `thm:distance` Projection contracts squared distances. -/
theorem stable (π : S → ℝ) (x y : (X → S) → ℝ) :
    let R := equations X π
    pairing (R x - R y) (R x - R y) ≤ pairing (x-y) (x-y) := by
  simpa only [map_sub,sub_zero] using
    (closest_fit π (x-y) 0 (Submodule.zero_mem _)).1

/-- `thm:distance` A row has squared norm equal to its diagonal entry and at most one. -/
theorem frame_bound (π : S → ℝ) (χ : X → S) :
    (∑ ψ, (entry π χ ψ)^2) = entry π χ χ ∧ entry π χ χ ≤ 1 := by
  let e := unitPoint χ
  let R := equations X π
  have hh : (∑ ψ, (entry π χ ψ)^2) = entry π χ χ := by
    have h := congrFun (equations_idempotent π e) χ
    rw [equations_apply π (R e)] at h
    simp only [sq]
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl (fun ψ _ => by rw [entry_symmetry π χ ψ]; rfl)
  refine ⟨hh, ?_⟩
  have hc : pairing (R e) (R e) ≤ pairing e e := by
    simpa using stable π e 0
  have he : pairing e e = 1 := by simp [pairing,e,unitPoint]
  rw [he] at hc
  rw [← hh]
  simp only [entry_symmetry π χ,sq]
  exact hc

end ExtraTaxon
