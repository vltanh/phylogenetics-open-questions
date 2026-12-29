module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace QuartetKmer

theorem eventually_above_of_deriv_pos {q : ℝ → ℝ} {d : ℝ}
    (hq : HasDerivAt q d 0) (hd : 0 < d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), q 0 < q t := by
  have hs := hq.tendsto_slope_zero_right (Ioi_mem_nhds hd)
  filter_upwards [hs, self_mem_nhdsWithin] with t ht htpos
  have hp : 0 < t⁻¹ * (q t - q 0) := by simpa using ht
  have htpos' : 0 < t := htpos
  by_contra! h
  have hn : t⁻¹ * (q t - q 0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (inv_pos.mpr htpos')) (sub_nonpos.mpr h)
  exact (not_lt_of_ge hn) hp

section Normed

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An inward derivative of the local inverse gives interior parameter values
along a sufficiently short positive observation ray. -/
theorem local_inverse_eventually_inward
    {f : E → F} {J : E ≃L[ℝ] F} {a : E}
    (hf : HasStrictFDerivAt f (J : E →L[ℝ] F) a)
    (ell : E →L[ℝ] ℝ) (v : F) (hv : 0 < ell (J.symm v)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ell a < ell (hf.localInverse f J a (f a + t • v)) := by
  have hray : HasDerivAt (fun t : ℝ => f a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (f a)
  have hinv : HasDerivAt
      (fun t : ℝ => hf.localInverse f J a (f a + t • v)) (J.symm v) 0 := by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe] using
      hf.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 hray (by simp)
  have hscalar : HasDerivAt
      (fun t : ℝ => ell (hf.localInverse f J a (f a + t • v)))
      (ell (J.symm v)) 0 := by
    simpa only [Function.comp_def] using ell.hasFDerivAt.comp_hasDerivAt 0 hinv
  simpa using eventually_above_of_deriv_pos hscalar hv

theorem overlap_two_constraints
    {f g : E → F} {J K : E ≃L[ℝ] F} {a b : E}
    (hf : HasStrictFDerivAt f (J : E →L[ℝ] F) a)
    (hg : HasStrictFDerivAt g (K : E →L[ℝ] F) b)
    (hab : f a = g b)
    (ell₁ ell₂ m₁ m₂ : E →L[ℝ] ℝ) (v : F)
    (hv₁ : 0 < ell₁ (J.symm v)) (hv₂ : 0 < ell₂ (K.symm v))
    (hm₁ : 0 < m₁ (J.symm v)) (hm₂ : 0 < m₂ (K.symm v))
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (ha : a ∈ U) (hb : b ∈ V) :
    ∃ W : Set F, IsOpen W ∧ W.Nonempty ∧
      W ⊆ (f '' (U ∩ {x | ell₁ a < ell₁ x ∧ m₁ a < m₁ x})) ∩
        (g '' (V ∩ {x | ell₂ b < ell₂ x ∧ m₂ b < m₂ x})) := by
  let e := hf.toOpenPartialHomeomorph f
  let e' := hg.toOpenPartialHomeomorph g
  let A : Set E := U ∩ {x | ell₁ a < ell₁ x ∧ m₁ a < m₁ x}
  let B : Set E := V ∩ {x | ell₂ b < ell₂ x ∧ m₂ b < m₂ x}
  have hA : IsOpen A := hU.inter ((isOpen_lt continuous_const ell₁.continuous).inter
    (isOpen_lt continuous_const m₁.continuous))
  have hB : IsOpen B := hV.inter ((isOpen_lt continuous_const ell₂.continuous).inter
    (isOpen_lt continuous_const m₂.continuous))
  let W : Set F := (e '' (e.source ∩ A)) ∩ (e' '' (e'.source ∩ B))
  have hW : IsOpen W :=
    (e.isOpen_image_source_inter hA).inter (e'.isOpen_image_source_inter hB)
  have hray : Tendsto (fun t : ℝ => f a + t • v) (𝓝 0) (𝓝 (f a)) := by
    have hc : ContinuousAt (fun t : ℝ => f a + t • v) 0 := by fun_prop
    simpa using hc.tendsto
  have hray' : Tendsto (fun t : ℝ => f a + t • v) (𝓝 0) (𝓝 (g b)) := by
    simpa only [hab] using hray
  have hx : Tendsto (fun t : ℝ => hf.localInverse f J a (f a + t • v))
      (𝓝 0) (𝓝 a) := hf.localInverse_tendsto.comp hray
  have hy : Tendsto (fun t : ℝ => hg.localInverse g K b (f a + t • v))
      (𝓝 0) (𝓝 b) := hg.localInverse_tendsto.comp hray'
  have heU : e.source ∩ U ∈ 𝓝 a :=
    (e.open_source.inter hU).mem_nhds ⟨hf.mem_toOpenPartialHomeomorph_source, ha⟩
  have heV : e'.source ∩ V ∈ 𝓝 b :=
    (e'.open_source.inter hV).mem_nhds ⟨hg.mem_toOpenPartialHomeomorph_source, hb⟩
  have hxU : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      hf.localInverse f J a (f a + t • v) ∈ e.source ∩ U :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hx heU)
  have hyV : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      hg.localInverse g K b (f a + t • v) ∈ e'.source ∩ V :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hy heV)
  have hix := local_inverse_eventually_inward hf ell₁ v hv₁
  have hiy : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ell₂ b < ell₂ (hg.localInverse g K b (f a + t • v)) := by
    simpa only [hab] using local_inverse_eventually_inward hg ell₂ v hv₂
  have hjx := local_inverse_eventually_inward hf m₁ v hm₁
  have hjy : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      m₂ b < m₂ (hg.localInverse g K b (f a + t • v)) := by
    simpa only [hab] using local_inverse_eventually_inward hg m₂ v hm₂
  have hfx : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      f (hf.localInverse f J a (f a + t • v)) = f a + t • v :=
    (hray.eventually hf.eventually_right_inverse).filter_mono nhdsWithin_le_nhds
  have hgy : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      g (hg.localInverse g K b (f a + t • v)) = f a + t • v :=
    (hray'.eventually hg.eventually_right_inverse).filter_mono nhdsWithin_le_nhds
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), f a + t • v ∈ W := by
    filter_upwards [hxU, hyV, hix, hiy, hjx, hjy, hfx, hgy] with t hx' hy' hix' hiy' hjx' hjy' hfx' hgy'
    constructor
    · exact ⟨hf.localInverse f J a (f a + t • v),
        ⟨hx'.1, hx'.2, hix', hjx'⟩, hfx'⟩
    · exact ⟨hg.localInverse g K b (f a + t • v),
        ⟨hy'.1, hy'.2, hiy', hjy'⟩, hgy'⟩
  obtain ⟨t, ht⟩ := hmem.exists
  refine ⟨W, hW, ⟨f a + t • v, ht⟩, ?_⟩
  rintro y ⟨⟨x, hx', hxy⟩, ⟨z, hz', hzy⟩⟩
  exact ⟨⟨x, hx'.2, hxy⟩, ⟨z, hz'.2, hzy⟩⟩

theorem exists_open_overlap_of_inward_direction
    {f g : E → F} {J K : E ≃L[ℝ] F} {a b : E}
    (hf : HasStrictFDerivAt f (J : E →L[ℝ] F) a)
    (hg : HasStrictFDerivAt g (K : E →L[ℝ] F) b)
    (hab : f a = g b)
    (ell₁ ell₂ : E →L[ℝ] ℝ) (v : F)
    (hv₁ : 0 < ell₁ (J.symm v)) (hv₂ : 0 < ell₂ (K.symm v))
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (ha : a ∈ U) (hb : b ∈ V) :
    ∃ W : Set F, IsOpen W ∧ W.Nonempty ∧
      W ⊆ (f '' (U ∩ {x | ell₁ a < ell₁ x})) ∩
        (g '' (V ∩ {x | ell₂ b < ell₂ x})) := by
  simpa only [and_self] using overlap_two_constraints hf hg hab ell₁ ell₂ ell₁ ell₂ v
    hv₁ hv₂ hv₁ hv₂ hU hV ha hb

end Normed

section Topological

variable {E F G : Type*}
variable [TopologicalSpace E] [TopologicalSpace F]

/-- An open observation overlap gives an open set of ambiguous source
parameters whenever the source observation map is continuous on its domain. -/
theorem exists_open_source_ambiguity
    {f : E → F} {g : G → F} {D : Set E} {D' : Set G} {W : Set F}
    (hD : IsOpen D) (hf : ContinuousOn f D)
    (hW : IsOpen W) (hne : W.Nonempty)
    (hsub : W ⊆ (f '' D) ∩ (g '' D')) :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U ⊆ D ∧
      ∀ x ∈ U, ∃ y ∈ D', g y = f x := by
  let U : Set E := D ∩ f ⁻¹' W
  have hopen : IsOpen U := hf.isOpen_inter_preimage hD hW
  obtain ⟨z, hz⟩ := hne
  obtain ⟨x, hx, hfx⟩ := (hsub hz).1
  have hxU : x ∈ U := ⟨hx, by simpa only [Set.mem_preimage, hfx] using hz⟩
  refine ⟨U, hopen, ⟨x, hxU⟩, Set.inter_subset_left, ?_⟩
  intro a ha
  exact (hsub ha.2).2

end Topological

end QuartetKmer
