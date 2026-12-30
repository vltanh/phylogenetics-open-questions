module

public import Bicomb.ChildRigid

@[expose] public noncomputable section
namespace Bicomb.ChildRule
open GroupElimination

variable {W : Weights} {v : ℕ → ℕ → ℝ} {N : ℕ}

theorem compare (hv : ChildRule W v N) (i j : ℕ)
    (hi : 0 < i) (hj : 0 < j) (hn : i+j+2 ≤ N) :
    pairMass W v i j * v 1 (i+j-1) - pairMass W v 1 (i+j-1) * v i j = 0 := by
  obtain ⟨r,hr⟩ := hv.pair (i+j) (by omega) hn
  unfold pairMass
  rw [hr i j hi hj rfl,hr 1 (i+j-1) (by decide) (by omega) (by omega)]
  ring

private theorem comb_rate (n : ℕ) :
    clade GroupElimination.comb 2 n = 2 / (((n:ℝ)+1)*(n+2)) := by
  induction n with
  | zero => norm_num [clade]
  | succ n ih =>
    rw [comb_clade_succ (by decide),ih]
    push_cast
    field_simp
    ring

set_option maxHeartbeats 800000 in
theorem comb_quartet (h : ChildRule GroupElimination.comb v N) (hn : 7 ≤ N) :
    v 2 2 = 0 ∨ v 2 2 = 1/15 := by
  have d11 := h.down 1 1 (by decide) (by decide) (by omega)
  have d12 := h.down 1 2 (by decide) (by decide) (by omega)
  have d13 := h.down 1 3 (by decide) (by decide) (by omega)
  have d22 := h.down 2 2 (by decide) (by decide) (by omega)
  have d14 := h.down 1 4 (by decide) (by decide) (by omega)
  have d23 := h.down 2 3 (by decide) (by decide) (by omega)
  have d15 := h.down 1 5 (by decide) (by decide) (by omega)
  have d24 := h.down 2 4 (by decide) (by decide) (by omega)
  have d33 := h.down 3 3 (by decide) (by decide) (by omega)
  norm_num [h.base,split,weight,scale,GroupElimination.comb,
    h.symm 2 1 (by decide) (by decide),
    h.symm 3 2 (by decide) (by decide),
    h.symm 4 3 (by decide) (by decide)] at d11 d12 d13 d22 d14 d23 d15 d24 d33
  have f12 : v 1 2 = 1/3 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have f13 : v 1 3 = (1 - 3*(v 2 2))/4 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have f14 : v 1 4 = -(v 2 2) + (1/5)*1 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have f23 : v 2 3 = (v 2 2)/2 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have f15 : v 1 5 = (-15*(v 2 2) + 10*(v 3 3) + 2)/12 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have f24 : v 2 4 = (v 2 2)/2 - (v 3 3) := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have f16 : v 1 6 = -3*(v 2 2)/2 + 2*(v 3 3) + (1/7)*1 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have f25 : v 2 5 = ((v 2 2) - 3*(v 3 3))/2 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have f34 : v 3 4 = (v 3 3)/2 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have a := h.compare 2 2 (by decide) (by decide) (by omega)
  simp only [pairMass, comb_rate] at a
  norm_num [split,weight,scale,GroupElimination.comb,
    h.symm 4 2 (by decide) (by decide),
    f12, f13, f14, f23, f15, f24, f16, f25, f34] at a
  have a₁ : -15*(v 2 2)^2 + 10*(v 2 2)*(v 3 3) + 3*(v 2 2) - 10*(v 3 3) = 0 := by linear_combination 120*a
  have b := h.compare 2 3 (by decide) (by decide) (by omega)
  simp only [pairMass, comb_rate] at b
  norm_num [split,weight,scale,GroupElimination.comb,
    h.symm 4 3 (by decide) (by decide),
    f12, f13, f14, f23, f15, f24, f16, f25, f34] at b
  have b₁ : -105*(v 2 2)^2 + 140*(v 2 2)*(v 3 3) + 11*(v 2 2) - 28*(v 3 3) = 0 := by linear_combination 2100*b
  have e : (v 2 2)*(15*(v 2 2) - 1)*(35*(v 2 2) + 13) = 0 := by
    linear_combination (14*(1 - 5*(v 2 2)))*a₁ + (5*((v 2 2) - 1))*b₁
  have hp := h.nonneg 2 2 (by decide) (by decide)
  simp only [mul_eq_zero] at e
  rcases e with (a|a)|a
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exfalso; linarith

set_option maxHeartbeats 800000 in
theorem pda_quartet (h : ChildRule GroupElimination.pda v N) (hn : 7 ≤ N) :
    v 2 2 = 1/12 ∨ v 2 2 = 1/15 := by
  have d11 := h.down 1 1 (by decide) (by decide) (by omega)
  have d12 := h.down 1 2 (by decide) (by decide) (by omega)
  have d13 := h.down 1 3 (by decide) (by decide) (by omega)
  have d22 := h.down 2 2 (by decide) (by decide) (by omega)
  have d14 := h.down 1 4 (by decide) (by decide) (by omega)
  have d23 := h.down 2 3 (by decide) (by decide) (by omega)
  have d15 := h.down 1 5 (by decide) (by decide) (by omega)
  have d24 := h.down 2 4 (by decide) (by decide) (by omega)
  have d33 := h.down 3 3 (by decide) (by decide) (by omega)
  norm_num [h.base,pda_split,pda_clade,odd,
    h.symm 2 1 (by decide) (by decide),
    h.symm 3 2 (by decide) (by decide),
    h.symm 4 3 (by decide) (by decide)] at d11 d12 d13 d22 d14 d23 d15 d24 d33
  have f12 : v 1 2 = 1/3 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have f13 : v 1 3 = (1 - 3*(v 2 2))/4 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have f14 : v 1 4 = 3*(1 - 5*(v 2 2))/14 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have f23 : v 2 3 = (75*(v 2 2) - 1)/140 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have f15 : v 1 5 = (-225*(v 2 2) + 140*(v 3 3) + 31)/156 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have f24 : v 2 4 = (45*(v 2 2) - 80*(v 3 3) - 1)/78 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have f16 : v 1 6 = 5*(-105*(v 2 2) + 126*(v 3 3) + 11)/286 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have f25 : v 2 5 = (3075*(v 2 2) - 7980*(v 3 3) - 77)/5148 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have f34 : v 3 4 = (105*(v 2 2) + 5880*(v 3 3) - 11)/12012 := by linarith only [d11, d12, d13, d22, d14, d23, d15, d24, d33]
  have a := h.compare 2 2 (by decide) (by decide) (by omega)
  simp only [pairMass, pda_clade (by decide : 0 < 2)] at a
  norm_num [pda_split,pda_clade,odd,
    h.symm 4 2 (by decide) (by decide),
    f12, f13, f14, f23, f15, f24, f16, f25, f34] at a
  have a₁ : -3645*(v 2 2)^2 + 3360*(v 2 2)*(v 3 3) + 1506*(v 2 2) - 3920*(v 3 3) - 49 = 0 := by linear_combination 32760*a
  have b := h.compare 2 3 (by decide) (by decide) (by omega)
  simp only [pairMass, pda_clade (by decide : 0 < 2)] at b
  norm_num [pda_split,pda_clade,odd,
    h.symm 4 3 (by decide) (by decide),
    f12, f13, f14, f23, f15, f24, f16, f25, f34] at b
  have b₁ : -31275*(v 2 2)^2 + 50400*(v 2 2)*(v 3 3) + 9015*(v 2 2) - 21840*(v 3 3) - 286 = 0 := by linear_combination 630630*b
  have e : (12*(v 2 2) - 1)*(15*(v 2 2) - 1)*(60*(v 2 2) + 7) = 0 := by
    linear_combination (-90*(v 2 2)/13 + 3*1)*a₁ + ((6*(v 2 2) - 7)/13)*b₁
  have hp := h.nonneg 2 2 (by decide) (by decide)
  simp only [mul_eq_zero] at e
  rcases e with (a|a)|a
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exfalso; linarith

end Bicomb.ChildRule
