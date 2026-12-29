module

public import ExtraTaxon.ProjectionDefs

@[expose] public section

noncomputable section
open scoped BigOperators Classical

namespace ExtraTaxon

variable {I : Type} [Fintype I]

theorem pairing_comm (u v : I → ℝ) : pairing u v = pairing v u := by
  change ∑ i, u i * v i = ∑ i, v i * u i
  simp only [mul_comm]

theorem pairing_nonnegative (u : I → ℝ) : 0 ≤ pairing u u := by
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))

theorem pairing_zero (u : I → ℝ) : pairing u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (fun i _ => mul_self_nonneg (u i))).mp h
    funext i
    exact mul_self_eq_zero.mp (hh i (Finset.mem_univ i))
  · rintro rfl
    exact map_zero _

theorem reject_eq (u x : I → ℝ) :
    reject u x = x - (pairing u x / pairing u u) • u := by
  rfl

theorem reject_orthogonal (u x : I → ℝ) : pairing u (reject u x) = 0 := by
  by_cases h : pairing u u = 0
  · rw [(pairing_zero u).mp h,pairing_comm,map_zero]
  rw [reject_eq,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ h,sub_self]

theorem sweep_in_span (qs : List (I → ℝ)) (x : I → ℝ) :
    x - sweep qs x ∈ Submodule.span ℝ {u | u ∈ qs} := by
  induction qs generalizing x with
  | nil => simp [sweep]
  | cons q tail ih =>
    let V := Submodule.span ℝ {u | u ∈ q :: tail}
    have hsub : Submodule.span ℝ {u | u ∈ tail} ≤ V :=
      Submodule.span_mono (fun _ h => List.mem_cons_of_mem _ h)
    have hu : sweep tail q ∈ V := by
      have hq : q ∈ V := Submodule.subset_span List.mem_cons_self
      simpa using V.sub_mem hq (hsub (ih q))
    rw [sweep,LinearMap.comp_apply,reject_eq,sub_sub_eq_add_sub,add_sub_right_comm]
    exact V.add_mem (hsub (ih x)) (V.smul_mem _ hu)

theorem sweep_orthogonal (qs : List (I → ℝ)) (x u : I → ℝ)
    (hu : u ∈ Submodule.span ℝ {v | v ∈ qs}) : pairing u (sweep qs x) = 0 := by
  induction qs generalizing x u with
  | nil =>
    have : u = 0 := by simpa using hu
    rw [this,pairing_comm,map_zero]
  | cons q tail ih =>
    rw [sweep, LinearMap.comp_apply,pairing_comm]
    have vanish (v : I → ℝ) (hv : v ∈ Submodule.span ℝ {w | w ∈ tail}) :
        pairing (reject (sweep tail q) (sweep tail x)) v = 0 := by
      rw [pairing_comm,reject_eq,map_sub,map_smul,ih x v hv,ih q v hv,smul_zero,sub_zero]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · intro v hv
      rcases List.mem_cons.mp hv with he|ht
      · subst v
        have h := vanish _ (sweep_in_span tail q)
        rwa [map_sub, pairing_comm _ (sweep tail q),reject_orthogonal,sub_zero] at h
      exact vanish _ (Submodule.subset_span ht)
    · exact map_zero _
    · intro v w _ _ hv hw
      rw [map_add,hv,hw,add_zero]
    · intro a v _ hv
      rw [map_smul,hv,smul_zero]

theorem residual_unique (V : Submodule ℝ (I → ℝ)) (x y z : I → ℝ)
    (hy : x-y ∈ V) (hz : x-z ∈ V)
    (h : ∀ u ∈ V, pairing u y = 0) (k : ∀ u ∈ V, pairing u z = 0) : y = z := by
  have hh : y-z ∈ V := by simpa using V.sub_mem hz hy
  apply sub_eq_zero.mp
  rw [← pairing_zero,map_sub,h _ hh,k _ hh,sub_zero]

theorem sweep_unique (qs : List (I → ℝ)) (x y : I → ℝ)
    (hy : x-y ∈ Submodule.span ℝ {u | u ∈ qs})
    (ho : ∀ v ∈ Submodule.span ℝ {u | u ∈ qs}, pairing v y = 0) :
    sweep qs x = y := by
  exact residual_unique _ x _ y (sweep_in_span qs x) hy (sweep_orthogonal qs x) ho

theorem sweep_order (qs rs : List (I → ℝ))
    (h : Submodule.span ℝ {u | u ∈ qs} = Submodule.span ℝ {u | u ∈ rs}) :
    sweep qs = sweep rs := by
  apply LinearMap.ext
  intro x
  exact sweep_unique qs _ _ (h.symm ▸ sweep_in_span rs x) fun v hv =>
    sweep_orthogonal rs x v (h ▸ hv)

theorem sweep_symmetric (qs : List (I → ℝ)) (x y : I → ℝ) :
    pairing x (sweep qs y) = pairing (sweep qs x) y := by
  have a := sweep_orthogonal qs y _ (sweep_in_span qs x)
  have b := sweep_orthogonal qs x _ (sweep_in_span qs y)
  rw [pairing_comm,map_sub,sub_eq_zero] at a b
  rw [pairing_comm] at a
  rw [a,pairing_comm (sweep qs y),b]

theorem sweep_entry (qs : List (I → ℝ)) (x : I → ℝ) (i : I) :
    sweep qs x i = ∑ j, sweep qs (unitPoint i) j * x j := by
  change _ = pairing (sweep qs (unitPoint i)) x
  rw [← sweep_symmetric]
  simp [pairing,unitPoint]

theorem linear_expand (L : (I → ℝ) →ₗ[ℝ] ℝ) (x : I → ℝ) :
    L x = ∑ i, L (unitPoint i) * x i := by
  have h : x = ∑ i, x i • unitPoint i := by
    ext i
    simp [unitPoint]
  conv => lhs; rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

end ExtraTaxon
