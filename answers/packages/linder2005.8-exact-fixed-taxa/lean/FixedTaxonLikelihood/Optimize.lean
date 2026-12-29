module
public import FixedTaxonLikelihood.Sample
public import FixedTaxonLikelihood.Model

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihoodProof

/-- `thm:fixed` Global optimization and finite attainment for the pruning polynomials. -/
theorem pruned_optimization {d n r m : ℕ} (hr : 2 ≤ r) (T : Plan d n)
    (data : Fin m → Fin n → Fin r) (c : Counts m) (observed : ∀ s, 0 < c s)
    (samples : (Fin d → Coord) → Finset (Parameters d))
    (hs : Sampled (fun i => site T (data i)) c samples) :
    let p : Factors d m := fun i => site T (data i)
    ∃ tag z, z ∈ samples tag ∧ z ∈ cube d ∧
      (∀ y ∈ cube d, likelihood p c y ≤ likelihood p c z) ∧
      ((∃ y ∈ cube d, (∀ i, 0 < y i) ∧ likelihood p c y = likelihood p c z) ↔
        ∃ τ w, w ∈ samples τ ∧ (∀ i, τ i ≠ .lower) ∧ likelihood p c w = likelihood p c z) ∧
      ((∃ y ∈ interiorCube d, likelihood p c y = likelihood p c z) ↔
        ∃ τ w, w ∈ samples τ ∧ (∀ i, τ i = .free) ∧ likelihood p c w = likelihood p c z) := by
  intro p
  have hn (x) (hx : x ∈ cube d) (i) : 0 ≤ probability p x i :=
    (site_bounds hr T (data i) x hx).1
  have hz : (0 : Parameters d) ∈ cube d := fun _ => ⟨le_rfl,zero_le_one⟩
  have hp (i) : 0 < probability p 0 i :=
    (site_bounds hr T (data i) 0 hz).2 (fun _ => zero_lt_one)
  obtain ⟨tag,z,hmem,hcube,best⟩ := samples_maximize p c observed hn 0 hz hp samples hs
  refine ⟨tag,z,hmem,hcube,best,?_,?_⟩
  · refine samples_capture_finite_attainment p c z hcube best samples hs.1 ?_ ?_
    · intro y hy he
      exact cube_maximum_stationary p c observed hn 0 hz hp y hy
        (fun u hu => (best u hu).trans_eq he.symm)
    · intro τ y hy
      obtain ⟨w,hw,hγ⟩ := hs.2 τ y hy
      exact ⟨w,hw,(stationary_constancy p c τ y w hγ).symm⟩
  · constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨τ,w,hw,h⟩ := (strict_threshold p c observed hn 0 hz hp samples hs
        (likelihood p c z)).mp ⟨y,hy,he.ge⟩
      have h' := h.resolve_left (not_lt_of_ge (best w (face_cube (hs.1 τ w hw).1)))
      exact ⟨τ,w,hw,h'.2,h'.1.symm⟩
    · rintro ⟨τ,w,hw,hf,he⟩
      exact ⟨w,(face_interior (hs.1 τ w hw).1).mpr hf, he⟩

end FixedTaxonLikelihoodProof
