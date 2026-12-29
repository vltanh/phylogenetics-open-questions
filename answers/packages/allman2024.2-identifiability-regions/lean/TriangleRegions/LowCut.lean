module

public import TriangleRegions.Slice

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Small

variable {ρ A B l g t : ℝ}

def L₀ (ρ : ℝ) := (2-ρ)/(2*ρ)

theorem L₀_eq (u : 0 < ρ) : ρ*(1+2*L₀ ρ) = 2 := by unfold L₀; field_simp; ring

theorem L₀_F (u : 0 < ρ) (A : ℝ) : 2*ρ*F ρ A (L₀ ρ) = -I ρ A := by
  unfold F I L₀
  field_simp
  ring

theorem above_L₀ (u : 0 < ρ) (k : 2 < ρ*(1+2*l)) : L₀ ρ < l :=
  (div_lt_iff₀ (by positivity : 0 < 2*ρ)).mpr (by linarith)

theorem F_eq (ρ A l : ℝ) : F ρ A l = 1-l-A*(1-ρ*l) := by unfold F; ring

theorem F_earlier (s : A*(1-ρ*l) < 1-l) (o : 0 < l) (w : ρ*l < 1)
    (y : ρ ≤ 1) (a₀ : 0 < A) (h : t < l) : 0 < F ρ A t := by
  have a : A < 1 := by
    apply (mul_lt_mul_iff_left₀ (sub_pos.mpr w)).mp
    linarith [mul_le_mul_of_nonneg_right y o.le]
  have b : 0 < 1-ρ*A := by nlinarith
  unfold F
  linarith [mul_pos b (sub_pos.mpr h)]

theorem cut.low (s : cut ρ A B) (u : 0 < ρ) (a : 0 < A) (y : ρ ≤ 1) :
    B < 1 ∧ I ρ A < 0 ∧ 0 < F ρ A B := by
  obtain ⟨l,g,b,h⟩ := (rect_iff _ _ _).mp s
  have k := above_L₀ u (h.lower_bound y)
  obtain ⟨p,t,j,w,_,_,f,_⟩ := h
  have e := F_earlier f (p.trans t) w y a k
  have z := mul_pos (show 0 < 2*ρ by positivity) e
  rw [L₀_F u] at z
  exact ⟨b.trans j,neg_pos.mp z,F_earlier f (p.trans t) w y a b⟩

theorem low_cut (u : 0 < ρ) (a : 0 < A) (p : 0 < B) (y : ρ ≤ 1) (b : B < 1)
    (i : I ρ A < 0) (f : 0 < F ρ A B) : cut ρ A B := by
  let t := max B (L₀ ρ)
  have lt : L₀ ρ < 1 := (div_lt_one (by positivity : 0 < 2*ρ)).mpr
    (by unfold I at i; linarith [mul_pos a (sq_pos_of_pos u)])
  have h : t < 1 := max_lt b lt
  have z : 0 < F ρ A t := by
    rcases max_choice B (L₀ ρ) with l|l
    · exact (show t = B from l).symm ▸ f
    rw [show t = L₀ ρ from l]
    exact pos_of_mul_pos_right (by rw [L₀_F u]; exact neg_pos.mpr i) (by positivity)
  have n₁ : ∀ᶠ l in 𝓝 t, l < 1 := lt_near h continuousAt_id continuousAt_const
  have n₂ : ∀ᶠ l in 𝓝 t, 0 < F ρ A l := positive_near z (by unfold F; fun_prop)
  obtain ⟨l,w,l₁,x⟩ := right_choice (n₁.and n₂)
  have j := (le_max_left B (L₀ ρ)).trans_lt w
  have k := (le_max_right B (L₀ ρ)).trans_lt w
  have o := p.trans j
  have m : ρ*l < 1 := by nlinarith
  have q₀ : 2 < ρ*(1+2*l) := by linarith [L₀_eq u,mul_pos u (sub_pos.mpr k)]
  have A₁ : A < 1 := by
    apply (mul_lt_mul_iff_left₀ (sub_pos.mpr m)).mp
    rw [F_eq] at x
    linarith [mul_le_mul_of_nonneg_right y o.le]
  apply approach o le_rfl l₁ m _ _ _ _ j
  · unfold n
    linarith [sq_nonneg (1-l),mul_nonneg (mul_nonneg (sub_nonneg.mpr y) o.le)
      (show 0 ≤ 3-2*l by linarith)]
  · rw [q_edge]
    exact mul_pos (mul_pos o (sub_pos.mpr l₁)) (sub_pos.mpr q₀)
  · rwa [F_eq,sub_pos] at x
  rw [← sub_pos,W_identity]
  exact mul_pos (mul_pos o (sub_pos.mpr l₁))
    (sub_pos.mpr (by nlinarith))

end Small

end TriangleRegions
