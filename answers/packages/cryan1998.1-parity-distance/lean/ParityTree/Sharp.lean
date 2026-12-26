module
public import ParityTree.Bound
public import Mathlib.Analysis.Real.Sqrt
@[expose] public noncomputable section
namespace ParityTree
open Finset

theorem near_three (ρ r : ℝ) (h : 0 ≤ r) (e : ρ = 4*r + 4*r^2) (u : ρ ≤ 1) :
    Three (near ρ r) := by
  have a : 0 ≤ 1-2*r := by nlinarith [sq_nonneg r]
  have b : 0 ≤ low ρ := by unfold low; linarith
  have c : 0 ≤ high ρ := by unfold high; nlinarith
  let v (i : Bool) := if i then 1 + 2*r else 1-2*r
  have hv (i : Bool) : 0 ≤ v i := by unfold v; split <;> linarith
  let d (i j : Bool) : ℝ := if i = j then 1 else 0
  have hd (i j : Bool) : 0 ≤ d i j := by unfold d; split <;> norm_num
  let f : Factor := ⟨fun i => d false i / 8, v, v,fun i => by
    have := hd false i
    positivity,hv,hv⟩
  let g (i : Bool) : Factor :=
    ⟨d true,d i,fun j => if i = j then low ρ else high ρ,hd true,hd i,fun j => by
      split <;> assumption⟩
  refine ⟨f,g false,g true,?_⟩
  rintro ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;>
    simp [near,noisy,oddAt,f,g,v,d,term,high,low,e] <;> ring

theorem near_total (ρ r : ℝ) : (∑ s, near ρ r s) = 1 := by
  simp only [near,sum_add_distrib,noise_total]
  simp [Fintype.sum_prod_type]
  ring

theorem near_error (ρ r : ℝ) (h : 0 ≤ r) : error (noisy ρ) (near ρ r) = 2*r := by
  simp only [error,near,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [abs_of_nonneg h,abs_of_nonneg (show 0 ≤ r/2 by positivity)]
  ring

theorem sharp (ρ : ℝ) (l : 0 ≤ ρ) (u : ρ ≤ 1) :
    (∃ q : Table, Three q ∧ (∑ t, q t) = 1 ∧ error (noisy ρ) q = Real.sqrt (1+ρ) - 1) ∧
    (∀ q : Table, Three q → (∑ t, q t) = 1 → Real.sqrt (1+ρ) - 1 ≤ error (noisy ρ) q) := by
  let r := (Real.sqrt (1+ρ) - 1) / 2
  have h : 0 ≤ r := by
    have a := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+ρ by linarith)
    rw [Real.sqrt_one] at a
    unfold r
    linarith
  have e : ρ = 4*r + 4*r^2 := by
    unfold r
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+ρ by linarith)]
  constructor
  · refine ⟨_,near_three ρ r h e u,near_total ρ r,?_⟩
    rw [near_error _ _ h]
    unfold r
    ring
  intro q t m
  have n : 0 ≤ error (noisy ρ) q := sum_nonneg fun _ _ => abs_nonneg _
  rw [sub_le_iff_le_add,Real.sqrt_le_left (by linarith)]
  nlinarith [cube_bound ρ l q m t]

end ParityTree
