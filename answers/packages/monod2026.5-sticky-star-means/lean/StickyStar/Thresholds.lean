module

public import StickyStar.Coupons

@[expose] public section
namespace StickyStar
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X] {m : ℕ}

theorem relabeling_confidence [Nonempty (Frame X)] (u : Fin m → Array X) (hu : ∀ i, Ultrametric (u i))
    (B : ℝ) (hb : 0 < B) (hr : ∀ i, oscillation (u i) ≤ B)
    (δ : ℝ) (pos : 0 < δ) (small : δ ≤ 1)
    (enough : 32 * ((coords X).card : ℝ) * Real.log (4*((coords X).card : ℝ)/δ) ≤
      ∑ i, oscillation (u i) / B) :
    risk (fun σ : Fin m → Equiv.Perm X => ¬ isolatedStar (fun i => relabel (σ i) (u i))) ≤ δ := by
  let L : ℝ := (coords X).card
  let N := ∑ i, oscillation (u i)/B
  let z := Real.exp (-N/(32*L))
  have hl : 0 < L := by unfold L; exact_mod_cast coords_pos (X := X)
  have e : z ≤ δ/(4*L) := by
    rw [← inv_div,← Real.exp_log (show 0 < 4*L/δ by positivity),← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    rw [neg_div,neg_le_neg_iff,le_div_iff₀ (by positivity),mul_comm]
    exact enough
  have et : (1+z)^(coords X).card ≤ Real.exp (δ/4) := by
    have zp : 0 < z := Real.exp_pos _
    apply (pow_le_pow_left₀ (by positivity) (show 1+z ≤ Real.exp z by
      simpa only [add_comm] using Real.add_one_le_exp z) _).trans
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    change L*z ≤ δ/4
    rw [le_div_iff₀ (by positivity)] at e ⊢
    linarith
  have h : Real.exp (δ/4) ≤ 1 + δ/2 := by
    have b := (abs_le.mp (Real.exp_bound (n := 2) (x := δ/4)
      (by rw [abs_of_nonneg (by positivity)]; linarith) (by decide))).2
    norm_num [sum_range_succ,Nat.factorial] at b
    nlinarith
  apply (relabeling_bound u hu B hb hr).trans
  change 2*((1+z)^(coords X).card-1) ≤ δ
  linarith

theorem spike_confidence (t : Frame X) {C : Type*} [Fintype C] [Nontrivial C] [DecidableEq C]
    (a b : C → X) (distinct : ∀ c, a c ≠ b c)
    (separate : ∀ c d, (a c = a d ∧ b c = b d) ∨ (a c = b d ∧ b c = a d) → c = d)
    (δ : ℝ) (pos : 0 < δ) (small : δ ≤ 1/2)
    (few : (m : ℝ) ≤ ((Fintype.card C : ℝ)-1) * Real.log ((Fintype.card C : ℝ)/(2*δ))) :
    δ ≤ risk (fun σ : Fin m → C =>
      ¬ isolatedStar (fun i => spike (a (σ i)) (b (σ i)) (-1))) := by
  let M : ℝ := Fintype.card C
  have hm : 1 < M := by unfold M; exact_mod_cast Fintype.one_lt_card
  have hp : 0 < M := by linarith
  have hd : 0 < M-1 := by linarith
  let p := 1-1/M
  have pp : 0 < p := sub_pos.mpr ((div_lt_one hp).mpr hm)
  have hlog : -Real.log p ≤ 1/(M-1) := by
    rw [← Real.log_inv]
    apply (Real.log_le_sub_one_of_pos (inv_pos.mpr pp)).trans
    apply le_of_eq
    unfold p
    rw [show 1-1/M = (M-1)/M by field_simp]
    field_simp
    ring
  have bound : 2*δ/M ≤ p^m := by
    rw [← inv_div, ← Real.exp_log (show 0 < M/(2*δ) by positivity),
      ← Real.exp_neg]
    conv_rhs => rw [← Real.exp_log pp,← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have g : (m : ℝ) / (M-1) ≤ Real.log (M/(2*δ)) :=
      (div_le_iff₀ hd).mpr (by rw [mul_comm];exact few)
    have e := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ m by positivity)
    rw [mul_one_div] at e
    linarith
  apply le_trans _ (spike_failure t a b distinct separate m)
  change δ ≤ M*p^m/(1+M*p^m)
  rw [div_le_iff₀ hp] at bound
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right small (show 0 ≤ M*p^m by positivity)]

end
end StickyStar
