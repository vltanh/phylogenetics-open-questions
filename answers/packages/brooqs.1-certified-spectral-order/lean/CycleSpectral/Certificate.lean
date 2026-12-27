module

public import CycleSpectral.Residual
public import CycleSpectral.Deformation

open scoped Classical Topology

@[expose] public noncomputable section

namespace CycleSpectral

open Finset Filter Matrix

namespace Audit

open Z Brooqs

def crossN (v : Table) (i j : ℕ) :=
  minus (prod (v 1 i) (v 2 j)) (prod (v 2 i) (v 1 j))

def crossBound (v : Table) (i j : ℕ) (lo hi : Z) :=
  let d := times 1000000000000 (crossN v i j)
  lt (times (Nat.mul M M) lo) d && lt d (times (Nat.mul M M) hi)

def checkSigns (d : ℕ) (v : Table) (σ : ℕ → ℕ) :=
  allN d fun i =>
    let y := v 2 (σ i)
    let j := Nat.mod (Nat.add i 1) d
    (bif Nat.blt i (Nat.sub d 2) then Nat.blt (Nat.add y.p err) y.n
      else Nat.blt (Nat.add y.n err) y.p) &&
    lt (Z.mk (Nat.mul (Nat.mul M M) 2) 0) (times 100000000 (crossN v (σ i) (σ j)))

def confirms (d : ℕ) (v : Table) (tu tv a b : ℕ) (σ : ℕ → ℕ) (lo hi : Z) :=
  allN d (fun i => allN d (fun j => i == j || Nat.blt 0 (coef d i j))) &&
  checkDD d v 250 (Nat.sub d 1) true &&
  checkDD d v 700 2 false &&
  checkDD d v 700 (Nat.sub d 2) true &&
  checkDD d v a 3 false &&
  checkDD d v b (Nat.sub d 3) true &&
  checkRes d v 1 tu && checkRes d v 2 tv &&
  checkSigns d v σ &&
  crossBound v (Nat.sub d 2) (Nat.sub d 1) lo hi

variable {d : ℕ} {v : Table}

lemma positive (h : allN d (fun i => allN d
    (fun j => i == j || Nat.blt 0 (coef d i j))) = true) :
    ∀ i j, i ≠ j → 0 < pop d i j := by
  intro i j hij
  have hh := allN_spec (allN_spec h i) j
  simp only [Bool.or_eq_true,beq_iff_eq,Nat.blt_eq,← Fin.ext_iff,hij,false_or] at hh
  have he : 0 < (coef d i.val j.val : ℝ) := by exact_mod_cast hh
  rw [coef_spec] at he
  exact pos_of_mul_pos_right he (den_pos _).le

lemma basis_control (hd : 4 ≤ d) (a : Spectrum (pop d)) {x y t u : ℕ}
    (h1 : checkDD d v 250 (d-1) true = true)
    (h2 : checkDD d v 700 2 false = true)
    (h3 : checkDD d v 700 (d-2) true = true)
    (h4 : checkDD d v x 3 false = true)
    (h5 : checkDD d v y (d-3) true = true)
    (h6 : checkRes d v 1 t = true) (h7 : checkRes d v 2 u = true)
    (ht : 1 < (t:ℝ)/M ∧ (t:ℝ)/M < 699)
    (hu : 701 < (u:ℝ)/M ∧ (u:ℝ)/M + 1 < y) (hxy : (x:ℝ)+3 ≤ y) :
    ∃ p : TwoPlane (pop d), Separated p 3 ∧ Close v 1 p.u ∧ Close v 2 p.v := by
  have e₁ := lower a (by omega) (by omega) h1
  have e₂ := upper a (by decide) (by omega) h2
  have e₃ := lower a (by omega) (by omega) h3
  have e₄ := upper a (by decide) (by omega) h4
  have e₅ := lower a (by omega) (by omega) h5
  rw [show d-(d-1)=1 by omega] at e₁
  rw [show d-(d-2)=2 by omega] at e₃
  rw [show d-(d-3)=3 by omega] at e₅
  norm_num at e₁ e₂ e₃ e₄ e₅
  have rel := fun (z : Fin d → ℝ) (_ : Centered z) => lap_eq (constant_rows (boundaryPattern d)) z
  let p := a.pair hd rel
  obtain ⟨r,hr,hU⟩ := axis_close a h6 (by omega) (by
    intro i hi
    rcases lt_or_gt_of_ne hi with h|h
    · rw [show i.val = 0 by omega,a.bot]
      exact le_trans (by linarith) (neg_le_abs _)
    exact le_trans (by linarith [a.mono 2 i.val h i.isLt]) (le_abs_self _))
  obtain ⟨s,hs,hV⟩ := axis_close a h7 (by omega) (by
    intro i hi
    rcases lt_or_gt_of_ne hi with h|h
    · exact le_trans (by linarith [a.mono i.val 1 (by omega) (by omega)]) (neg_le_abs _)
    exact le_trans (by linarith [a.mono 3 i.val h i.isLt]) (le_abs_self _))
  refine ⟨p.signed hr hs,p.signed_sep hr hs ?_,hU,hV⟩
  intro w hw hu hv
  have h : (3:ℝ) ≤ a.val 3 - a.val 2 := by linarith
  exact (a.sep hd rel w hw hu hv).trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left h p.low) (dot_pos_zero w))

end Audit
end CycleSpectral
