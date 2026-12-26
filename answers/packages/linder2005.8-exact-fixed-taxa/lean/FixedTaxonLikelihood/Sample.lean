module
public import FixedTaxonLikelihood.Stationary
public import FixedTaxonLikelihood.Arc

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihoodProof

/-- `thm:fixed` Capturing stationary scores on each face decides finite attainment. -/
theorem samples_capture_finite_attainment {d m : ℕ} (p : Factors d m) (c : Counts m)
    (x : Parameters d) (_hx : x ∈ cube d)
    (_best : ∀ y ∈ cube d, likelihood p c y ≤ likelihood p c x)
    (samples : (Fin d → Coord) → Finset (Parameters d))
    (inStationary : ∀ tag y, y ∈ samples tag → y ∈ stationary p c tag)
    (maxStationary : ∀ y ∈ cube d, likelihood p c y = likelihood p c x →
      ∃ tag, y ∈ stationary p c tag)
    (sampleScores : ∀ tag y, y ∈ stationary p c tag →
      ∃ z ∈ samples tag, likelihood p c z = likelihood p c y) :
    (∃ y ∈ cube d, (∀ i, 0 < y i) ∧ likelihood p c y = likelihood p c x) ↔
      ∃ tag z, z ∈ samples tag ∧ (∀ i, tag i ≠ .lower) ∧
        likelihood p c z = likelihood p c x := by
  constructor
  · rintro ⟨y,hy,hf,he⟩
    obtain ⟨tag,hs⟩ := maxStationary y hy he
    obtain ⟨z,hz,he'⟩ := sampleScores tag y hs
    exact ⟨tag,z,hz,(face_finite hs.1).mp hf,he'.trans he⟩
  · rintro ⟨tag,z,hz,hf,he⟩
    have h := (inStationary tag z hz).1
    exact ⟨z,face_cube h,(face_finite h).mpr hf,he⟩

/-- `thm:fixed` Every closed-cube value is approached from strictly interior parameters. -/
theorem interior_approximation {d m : ℕ} (p : Factors d m) (c : Counts m)
    (x : Parameters d) (hx : x ∈ cube d) (b : ℝ) (hb : b < likelihood p c x) :
    ∃ y ∈ interiorCube d, b < likelihood p c y := by
  let γ : ℝ → Parameters d := fun t i => (1-t)*x i + t/2
  have hz : γ 0 = x := by ext i; simp [γ]
  have hc : Continuous γ := by unfold γ; fun_prop
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), b < likelihood p c (γ t) :=
    ((continuous_likelihood p c).comp hc).continuousAt.eventually
      (lt_mem_nhds (by simpa [hz] using hb))
  have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,h⟩ := (hi.and (hn.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨γ t, fun i => ?_, h⟩
  have hu := sub_pos.mpr ht.2
  have hl := ht.1
  have h1 := mul_nonneg hu.le (hx i).1
  have h2 := mul_le_of_le_one_right hu.le (hx i).2
  simp only [γ, Set.mem_Ioo]
  constructor <;> linarith

/-- `thm:fixed` A path representative on each stationary component suffices to find a global optimizer. -/
theorem samples_maximize {d m : ℕ} (p : Factors d m) (c : Counts m)
    (observed : ∀ s, 0 < c s)
    (nonnegative : ∀ x ∈ cube d, ∀ s, 0 ≤ probability p x s)
    (x₀ : Parameters d) (hx₀ : x₀ ∈ cube d)
    (positive : ∀ s, 0 < probability p x₀ s)
    (samples : (Fin d → Coord) → Finset (Parameters d))
    (hs : Sampled p c samples) :
    ∃ tag z, z ∈ samples tag ∧ z ∈ cube d ∧
      ∀ y ∈ cube d, likelihood p c y ≤ likelihood p c z := by
  obtain ⟨x,hx,best⟩ := exists_maximum p c
  obtain ⟨tag,ht⟩ := cube_maximum_stationary p c observed nonnegative x₀ hx₀ positive x hx best
  obtain ⟨z,hz,he⟩ := hs.2 tag x ht
  exact ⟨tag,z,hz,face_cube (hs.1 tag z hz).1,fun y hy =>
    (best y hy).trans_eq (stationary_constancy p c tag x z he)⟩

/-- `thm:fixed` Thresholds on the open cube require special care at equality. -/
theorem strict_threshold {d m : ℕ} (p : Factors d m) (c : Counts m)
    (observed : ∀ s, 0 < c s)
    (nonnegative : ∀ x ∈ cube d, ∀ s, 0 ≤ probability p x s)
    (x₀ : Parameters d) (hx₀ : x₀ ∈ cube d)
    (positive : ∀ s, 0 < probability p x₀ s)
    (samples : (Fin d → Coord) → Finset (Parameters d))
    (hs : Sampled p c samples) (b : ℝ) :
    (∃ y ∈ interiorCube d, b ≤ likelihood p c y) ↔
      ∃ tag z, z ∈ samples tag ∧
        (b < likelihood p c z ∨ (b = likelihood p c z ∧ ∀ i, tag i = .free)) := by
  constructor
  · rintro ⟨y,hy,hb⟩
    have hcy : y ∈ cube d := fun i => Set.Ioo_subset_Icc_self (hy i)
    obtain ⟨tag,z,hz,_,best⟩ :=
      samples_maximize p c observed nonnegative x₀ hx₀ positive samples hs
    rcases lt_or_eq_of_le (hb.trans (best y hcy)) with hlt | he
    · exact ⟨tag,z,hz,Or.inl hlt⟩
    have hbest : ∀ x ∈ cube d, likelihood p c x ≤ likelihood p c y :=
      fun x hx => ((best x hx).trans_eq he.symm).trans hb
    obtain ⟨τ,ht⟩ := cube_maximum_stationary p c observed nonnegative x₀ hx₀ positive y hcy hbest
    obtain ⟨w,hw,hγ⟩ := hs.2 τ y ht
    have hey := le_antisymm hb ((best y hcy).trans_eq he.symm)
    exact ⟨τ,w,hw,Or.inr ⟨hey.trans (stationary_constancy p c τ y w hγ),
      (face_interior ht.1).mp hy⟩⟩
  · rintro ⟨tag,z,hz,hlt | ⟨he,ht⟩⟩
    · obtain ⟨y,hy,hyb⟩ := interior_approximation p c z (face_cube (hs.1 tag z hz).1) b hlt
      exact ⟨y,hy,hyb.le⟩
    · exact ⟨z,(face_interior (hs.1 tag z hz).1).mpr ht,he.le⟩

end FixedTaxonLikelihoodProof
