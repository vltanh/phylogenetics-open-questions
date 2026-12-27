module

public import CycleSpectral.Basis

open scoped Classical Topology

@[expose] public noncomputable section

namespace CycleSpectral

open Finset Filter Matrix

open Brooqs

variable {d : ℕ} {F G : Matrix (Fin d) (Fin d) ℝ}

lemma TwoPlane.uu (p : TwoPlane F) : p.u ⬝ᵥ p.u = 1 := p.unit_u
lemma TwoPlane.vv (p : TwoPlane F) : p.v ⬝ᵥ p.v = 1 := p.unit_v
lemma TwoPlane.uv (p : TwoPlane F) : p.u ⬝ᵥ p.v = 0 := p.ortho
lemma TwoPlane.vu (p : TwoPlane F) : p.v ⬝ᵥ p.u = 0 := (dotProduct_comm _ _).trans p.ortho
lemma TwoPlane.eu (p : TwoPlane F) : F *ᵥ p.u = p.high • p.u := p.eigen_u
lemma TwoPlane.ev (p : TwoPlane F) : F *ᵥ p.v = p.low • p.v := p.eigen_v

private theorem intersection {n m : ℕ} (hm : m < n)
    (w : Fin n → Fin d → ℝ) (c : Fin m → Fin d → ℝ)
    (hC : ∀ i, Centered (w i))
    (hO : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    (μ₀ : ℝ)
    (hE : ∀ i, ∃ μᵢ : ℝ, μ₀ ≤ μᵢ ∧ F *ᵥ w i = μᵢ • w i) :
    ∃ z, Centered z ∧ 0 < z ⬝ᵥ z ∧ μ₀ * (z ⬝ᵥ z) ≤ z ⬝ᵥ (F *ᵥ z) ∧ ∀ j, z ⬝ᵥ c j = 0 := by
  obtain ⟨y,hy,ho⟩ := exists_ne_zero_sum_smul_orth hm w c
  refine ⟨∑ i, y i • w i,?_,dotProduct_self_pos ?_,?_,ho⟩
  · unfold Centered
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum,show ∀ i, ∑ j, w i j = 0 from hC,mul_zero,sum_const_zero]
  · intro he
    apply hy
    ext i
    have h := congrArg (w i ⬝ᵥ ·) he
    simpa [dotProduct_sum,dotProduct_smul,hO] using h
  rw [← sub_nonneg,quadForm_sum_smul]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  obtain ⟨x,hx,he⟩ := hE j
  rw [he,dotProduct_smul,smul_eq_mul,hO]
  split_ifs with h
  · subst i
    simp only [mul_one]
    exact mul_nonneg (mul_self_nonneg _) (sub_nonneg.mpr hx)
  simp

lemma error_form {e : ℝ} (he : 0 ≤ e) (herror : CenteredError F G e)
    (w : Fin d → ℝ) (hw : Centered w) :
    |w ⬝ᵥ (F *ᵥ w) - w ⬝ᵥ (G *ᵥ w)| ≤ e * (w ⬝ᵥ w) := by
  rw [← dotProduct_sub,← sub_mulVec]
  apply le_of_sq_le_sq _ (mul_nonneg he (dot_pos_zero _))
  rw [sq_abs]
  exact (dot_sq_le w _).trans <| (mul_le_mul_of_nonneg_left
    (show ((F-G) *ᵥ w) ⬝ᵥ ((F-G) *ᵥ w) ≤ e^2 * (w ⬝ᵥ w) from herror w hw) (dot_pos_zero w)).trans_eq
    (by ring)

theorem find_plane (hd : 4 ≤ d) (p : TwoPlane F) (hG : SymmetricConstant G)
    {δ e : ℝ} (he : 0 ≤ e) (hsep : Separated p δ) (herror : CenteredError F G e) :
    ∃ q : TwoPlane G, p.low - e ≤ q.low ∧ Separated q (δ - 2*e) := by
  have hs : G.IsSymm := Matrix.IsSymm.ext (fun i j => hG.1 j i)
  obtain ⟨ρ,hρ⟩ := hG.2
  let c := 1 + ∑ i, ∑ j, |G i j|
  let S : Matrix (Fin d) (Fin d) ℝ := fun i j => G i j + c
  have hS : S.IsSymm := Matrix.IsSymm.ext (fun i j => by unfold S; rw [hs.apply])
  have hpos (i j : Fin d) (_ : i ≠ j) : 0 < S i j := by
    have hu : |G i j| ≤ ∑ i, ∑ j, |G i j| :=
      (single_le_sum (f := fun j => |G i j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
        (single_le_sum (f := fun i => ∑ j, |G i j|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          (mem_univ i))
    unfold S c
    linarith [neg_le_abs (G i j)]
  obtain ⟨a,_⟩ := Spectrum.exists_basis hS (laplacian_sortedEigenvalues_gap hS hpos (by omega))
  let ρ' := ρ + d * c
  have rel (x : Fin d → ℝ) (hx : Centered x) :
      laplacian S *ᵥ x = ρ' • x - G *ᵥ x := by
    have hρ' : ∀ i, ∑ j, S i j = ρ' := fun i => by simp [S,ρ',sum_add_distrib,hρ]
    rw [lap_eq hρ']
    congr 1
    ext i
    simp [mulVec,dotProduct,S,add_mul,sum_add_distrib,← mul_sum,
      show ∑ j, x j = 0 from hx]
  let q := a.pair hd rel
  have low : p.low - e ≤ q.low := by
    obtain ⟨w,hw,hpos',hlo,horth⟩ :=
      intersection (n := 2) (m := 1) (by decide) ![p.u,p.v] ![q.u]
        (by intro i; fin_cases i; exact p.centered_u; exact p.centered_v)
        (by intro i j; fin_cases i <;> fin_cases j <;> simp [p.uu,p.vv,p.uv,p.vu])
        p.low (F := F) (by
          intro i
          fin_cases i
          · exact ⟨_,p.ordered,p.eu⟩
          exact ⟨_,le_rfl,p.ev⟩)
    have hs' : w ⬝ᵥ (G *ᵥ w) ≤ q.low * (w ⬝ᵥ w) := a.second hd rel hw (horth 0)
    exact le_of_mul_le_mul_right (by linarith [(abs_le.mp (error_form he herror w hw)).2]) hpos'
  refine ⟨q,low,?_⟩
  let w : Fin 3 → Fin d → ℝ := fun i => a.vec ⟨i.val+1,by omega⟩
  have eig (i : Fin 3) : ∃ x : ℝ, ρ' - a.val 3 ≤ x ∧ G *ᵥ w i = x • w i := by
    refine ⟨ρ' - a.val (i.val+1),sub_le_sub_left (a.mono _ _ (by omega) (by omega)) _,?_⟩
    have he := a.eig ⟨i.val+1,by omega⟩
    rw [rel _ (a.orth_const (by simp))] at he
    unfold w
    rw [sub_smul,show a.val (i.val+1) • a.vec ⟨i.val+1,by omega⟩ = _ from he.symm,sub_sub_cancel]
  obtain ⟨x,hx,hxp,hxg,hxo⟩ := intersection (m := 2) (by decide) w ![p.u,p.v]
    (fun _ => a.orth_const (by simp)) (by simp [w,a.orth,Fin.ext_iff]) _ eig
  have hu : x ⬝ᵥ (F *ᵥ x) ≤ (p.low - δ) * (x ⬝ᵥ x) := hsep x hx (hxo 0) (hxo 1)
  have ht : ρ' - a.val 3 ≤ p.low - δ + e :=
    le_of_mul_le_mul_right (by linarith [(abs_le.mp (error_form he herror x hx)).1]) hxp
  have ht' : ρ' - a.val 2 = q.low := rfl
  intro z hz h1 h2
  have himp : δ - 2*e ≤ a.val 3 - a.val 2 := by linarith
  exact (a.sep hd rel z hz h1 h2).trans <| mul_le_mul_of_nonneg_right
    (sub_le_sub_left himp q.low) (dot_pos_zero z)

end CycleSpectral
