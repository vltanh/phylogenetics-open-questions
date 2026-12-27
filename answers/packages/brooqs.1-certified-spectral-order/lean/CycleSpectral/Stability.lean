module

public import CycleSpectral.Deformation

open scoped Classical Topology

@[expose] public noncomputable section

namespace CycleSpectral

open Finset Filter Matrix

theorem stable_centered {d : ℕ} (hd : 4 ≤ d) (F G : Matrix (Fin d) (Fin d) ℝ)
    (hG : SymmetricConstant G)
    (plane : TwoPlane F) (order : Equiv.Perm (Fin d))
    (δ η e : ℝ) (hδ : 0 < δ) (hη : 0 < η) (he : 0 ≤ e)
    (hsep : Separated plane δ) (hgap : HasMargin (points plane) order η)
    (herror : CenteredError F G e) (hbound : e < δ*η/(4+η)) :
    Recovers G order := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨q,hq,hs⟩ := find_plane hd plane hG he hsep herror
  have hm : η ≤ 1 := (hgap.2 0).trans (plane.area_le _ _)
  rw [lt_div_iff₀ (by positivity)] at hbound
  have hlt : e < δ := by nlinarith
  have he' : 0 < δ-e := sub_pos.mpr hlt
  have hε : 4 * (e/(δ-e)) < η := by
    rw [← mul_div_assoc,div_lt_iff₀ he']
    linarith
  refine ⟨q,δ-2*e,?_,hs,deform hd plane q (div_nonneg he he'.le) (by linarith) hε ?_ ?_ hgap⟩
  · nlinarith [mul_le_mul_of_nonneg_left hm he'.le]
  · exact plane.res_bound hsep herror hlt q.centered_u q.uu q.eu (hq.trans q.ordered)
  · exact plane.res_bound hsep herror hlt q.centered_v q.vv q.ev hq

theorem stable_order {d : ℕ} (hd : 4 ≤ d) (F G : Matrix (Fin d) (Fin d) ℝ)
    (_hF : SymmetricConstant F) (hG : SymmetricConstant G)
    (plane : TwoPlane F) (order : Equiv.Perm (Fin d))
    (δ η e : ℝ) (hδ : 0 < δ) (hη : 0 < η) (he : 0 ≤ e)
    (hsep : Separated plane δ) (hgap : HasMargin (points plane) order η)
    (herror : CenteredError F G e) (hbound : e < δ*η/(4+η)) :
    Recovers G order := by
  exact stable_centered hd F G hG plane order δ η e hδ hη he hsep hgap herror hbound

open Phylogenetics

lemma angular_unique {d : ℕ} [NeZero d] {p : Fin d → ℝ × ℝ} {σ τ : Equiv.Perm (Fin d)}
    (h : AngularOrder p σ) (h' : AngularOrder p τ) : SameCyclicOrder σ τ := by
  obtain ⟨_,a,ha,hsa⟩ := angular_iff.mp h
  obtain ⟨_,b,hb,hsb⟩ := angular_iff.mp h'
  have h : a = b := eq_of_strictMono_comp (f := fun i => Complex.arg (complexPoint (p i))) hsa hsb
  subst b
  exact ha.symm.trans hb

private lemma exact_transport {d : ℕ} [NeZero d] {F : Matrix (Fin d) (Fin d) ℝ}
    (hd : 4 ≤ d) (p q : TwoPlane F) {ord : Equiv.Perm (Fin d)}
    (h : AngularOrder (points p) ord) {δ : ℝ} (hδ : 0 < δ) (hs : Separated p δ)
    (hl : p.low ≤ q.low) : AngularOrder (points q) ord := by
  have herr : CenteredError F F 0 := by
    intro w _
    simp [applyMatrix,dot]
  have hu := p.res_bound hs herr hδ q.centered_u q.uu q.eu
    (by simpa using hl.trans q.ordered)
  have hv := p.res_bound hs herr hδ q.centered_v q.vv q.ev (by simpa using hl)
  have ht := p.determinant q (by simp) (by norm_num) hu hv
  have h1 : p.res q.u = 0 :=
    dotProduct_self_eq_zero.mp (le_antisymm (by simpa using hu) (dot_pos_zero _))
  have h2 : p.res q.v = 0 :=
    dotProduct_self_eq_zero.mp (le_antisymm (by simpa using hv) (dot_pos_zero _))
  have h3 := angular_transform hd h (q.u ⬝ᵥ p.u) (q.u ⬝ᵥ p.v) (q.v ⬝ᵥ p.u) (q.v ⬝ᵥ p.v)
    (abs_pos.mp (by linarith))
  convert h3 using 1
  funext i
  exact Prod.ext (congrFun (sub_eq_zero.mp h1) i) (congrFun (sub_eq_zero.mp h2) i)

theorem unique_order {d : ℕ} (hd : 4 ≤ d) (F : Matrix (Fin d) (Fin d) ℝ)
    (σ τ : Equiv.Perm (Fin d)) (hs : Recovers F σ) (ht : Recovers F τ) :
    ∃ r : Fin d, (∀ i, σ i = τ (i+r)) ∨ ∀ i, σ i = τ (r-i) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨p,δ,hδ,hp,ho⟩ := hs
  obtain ⟨q,ε,hε,hq,hr⟩ := ht
  rcases le_total p.low q.low with h|h
  · exact angular_unique (exact_transport hd p q ho hδ hp h) hr
  exact angular_unique ho (exact_transport hd q p hr hε hq h)

end CycleSpectral
