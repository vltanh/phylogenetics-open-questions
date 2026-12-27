module

public import CycleSpectral.Defs

public import Brooqs.Common.Spectral.Certificates

open scoped Classical Topology

@[expose] public noncomputable section

namespace CycleSpectral

open Finset Filter Matrix

open Brooqs

variable {d : ℕ}

lemma dot_pos_zero (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

lemma dot_sq_le (x y : Fin d → ℝ) : (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ x y

lemma entry_sq_le (x : Fin d → ℝ) (i : Fin d) : x i ^ 2 ≤ x ⬝ᵥ x := by
  rw [dotProduct, sq]
  exact single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (mem_univ i)

structure Spectrum (S : Matrix (Fin d) (Fin d) ℝ) where
  symm : S.IsSymm
  val : ℕ → ℝ
  vec : Fin d → Fin d → ℝ
  orth : ∀ k l, vec k ⬝ᵥ vec l = if k = l then 1 else 0
  eig : ∀ k, laplacian S *ᵥ vec k = val k.val • vec k
  mono : ∀ i j, i ≤ j → j < d → val i ≤ val j
  bot : val 0 = 0
  pos : 0 < val 1

namespace Spectrum

variable {S F : Matrix (Fin d) (Fin d) ℝ}

theorem exists_basis (hS : S.IsSymm)
    (hgap : (sortedEigenvalues (laplacian S)).getD 0 0 = 0 ∧
      0 < (sortedEigenvalues (laplacian S)).getD 1 0) :
    ∃ a : Spectrum S, ∀ i, a.val i = (sortedEigenvalues (laplacian S)).getD i 0 := by
  obtain ⟨b,hb,he⟩ := exists_orthonormal_eigenbasis (laplacian_isSymm hS)
  exact ⟨⟨hS,fun k => (sortedEigenvalues (laplacian S)).getD k 0,b,hb,he,
      fun _ _ => sortedEigenvalues_getD_le (laplacian_isSymm hS),hgap.1,hgap.2⟩,fun i => rfl⟩

variable (a : Spectrum S)

theorem orth_const {i : Fin d} (hi : 0 < i.val) : Centered (a.vec i) :=
  sum_eq_zero_of_laplacian_eigen a.symm
    (a.pos.trans_le (a.mono _ _ hi i.isLt)).ne' (a.eig i)

theorem unit (k : Fin d) : a.vec k ⬝ᵥ a.vec k = 1 := by simp [a.orth]

theorem mono_fin : Monotone (fun k : Fin d => a.val k.val) :=
  fun _ j hij => a.mono _ _ hij j.isLt

theorem first [NeZero d] {w : Fin d → ℝ} (hw : Centered w) : a.vec 0 ⬝ᵥ w = 0 := by
  let ones : Fin d → ℝ := fun _ => 1
  have h (y : Fin d → ℝ) : ones ⬝ᵥ y = (ones ⬝ᵥ a.vec 0) * (a.vec 0 ⬝ᵥ y) := by
    rw [dotProduct_eq_sum_of_orthonormal a.orth ones y, sum_eq_single 0]
    · rw [dotProduct_comm (a.vec 0) ones]
    · intro i _ hi
      have hi' : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      have ht := a.orth_const hi'
      simp [dotProduct, ones, show ∑ j, a.vec i j = 0 from ht]
    · simp
  have hh : ones ⬝ᵥ a.vec 0 ≠ 0 := by
    intro he
    have ht := h ones
    simp [he] at ht
    have := ht
    simpa [ones] using congrFun this 0
  apply (mul_eq_zero.mp (show (ones ⬝ᵥ a.vec 0) * (a.vec 0 ⬝ᵥ w) = 0 by
    rw [← h]; simpa [dotProduct,ones,Centered] using hw)).resolve_left hh

def pair (hd : 4 ≤ d) {ρ : ℝ}
    (rel : ∀ x, Centered x → laplacian S *ᵥ x = ρ • x - F *ᵥ x) : TwoPlane F where
  u := a.vec ⟨1,by omega⟩
  v := a.vec ⟨2,by omega⟩
  high := ρ - a.val 1
  low := ρ - a.val 2
  eigen_u := by
    have he := a.eig ⟨1,by omega⟩
    rw [rel _ (a.orth_const (by simp))] at he
    change F *ᵥ a.vec ⟨1,by omega⟩ = (ρ - a.val 1) • a.vec ⟨1,by omega⟩
    rw [sub_smul]
    rw [show a.val 1 • a.vec ⟨1,by omega⟩ = _ from he.symm,sub_sub_cancel]
  eigen_v := by
    have he := a.eig ⟨2,by omega⟩
    rw [rel _ (a.orth_const (by simp))] at he
    change F *ᵥ a.vec ⟨2,by omega⟩ = (ρ - a.val 2) • a.vec ⟨2,by omega⟩
    rw [sub_smul]
    rw [show a.val 2 • a.vec ⟨2,by omega⟩ = _ from he.symm,sub_sub_cancel]
  unit_u := a.unit _
  unit_v := a.unit _
  ortho := by change _ ⬝ᵥ _ = 0; simp [a.orth]
  centered_u := a.orth_const (by simp)
  centered_v := a.orth_const (by simp)
  ordered := sub_le_sub_left (a.mono _ _ (by decide) (by omega)) _

theorem min_rayleigh {m : ℕ} (hm : m < d)
    {w : Fin d → ℝ} (hw : Centered w)
    (ho : ∀ i : Fin d, 0 < i.val → i.val < m → w ⬝ᵥ a.vec i = 0) :
    a.val m * (w ⬝ᵥ w) ≤ w ⬝ᵥ (laplacian S *ᵥ w) := by
  have : NeZero d := ⟨by omega⟩
  rw [← sub_nonneg, quadForm_eq_sum_of_eigenbasis (laplacian_isSymm a.symm)
    a.orth (e := fun i => a.val i.val) a.eig]
  refine sum_nonneg fun i _ => ?_
  rcases lt_or_ge i.val m with hi|hi
  · have hz : a.vec i ⬝ᵥ w = 0 := by
      by_cases hz : i = 0
      · subst i; exact a.first hw
      rw [dotProduct_comm]; exact ho i (Nat.pos_of_ne_zero (fun h => hz (Fin.ext h))) hi
    simp [hz]
  exact mul_nonneg (sub_nonneg.mpr (a.mono _ _ hi i.isLt)) (sq_nonneg _)

theorem sep (hd : 4 ≤ d) {ρ : ℝ}
    (rel : ∀ x, Centered x → laplacian S *ᵥ x = ρ • x - F *ᵥ x) :
    Separated (a.pair hd rel) (a.val 3 - a.val 2) := by
  intro w hw hu hv
  have h := a.min_rayleigh (m := 3) (by omega) hw (by
    intro i hi hi'
    have : i = ⟨1,by omega⟩ ∨ i = ⟨2,by omega⟩ := by
      rcases show i.val = 1 ∨ i.val = 2 by omega with h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases this with h|h
    · rw [h]; exact hu
    rw [h]; exact hv)
  rw [rel _ hw, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  change w ⬝ᵥ (F *ᵥ w) ≤ (ρ - a.val 2 - (a.val 3 - a.val 2)) * (w ⬝ᵥ w)
  linarith

theorem second (hd : 4 ≤ d) {ρ : ℝ}
    (rel : ∀ x, Centered x → laplacian S *ᵥ x = ρ • x - F *ᵥ x)
    {w : Fin d → ℝ} (hw : Centered w) (hu : dot w (a.pair hd rel).u = 0) :
    w ⬝ᵥ (F *ᵥ w) ≤ (a.pair hd rel).low * (w ⬝ᵥ w) := by
  have h := a.min_rayleigh (m := 2) (by omega) hw (by
    intro i hi hi'
    have : i = ⟨1,by omega⟩ := Fin.ext (by simp; omega)
    rw [this]
    exact hu)
  rw [rel _ hw, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  change _ ≤ (ρ - a.val 2) * (w ⬝ᵥ w)
  linarith

end Spectrum

lemma lap_eq {F : Matrix (Fin d) (Fin d) ℝ} {ρ : ℝ} (hρ : ∀ i, ∑ j, F i j = ρ)
    (x : Fin d → ℝ) : laplacian F *ᵥ x = ρ • x - F *ᵥ x := by
  ext i
  rw [laplacian_mulVec_apply]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul,hρ,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct]

end CycleSpectral
