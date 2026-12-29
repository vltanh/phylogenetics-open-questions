module

public import StickyStar.Boundary

@[expose] public section
namespace StickyStar
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem exp_local (x : ℝ) (h : |x| ≤ 1/4) :
    Real.exp x ≤ 1 + x + (2/3)*x^2 := by
  have e := (abs_le.mp (Real.exp_bound (n := 3) (x := x) (by linarith) (by decide))).2
  norm_num [sum_range_succ,Nat.factorial] at e
  rw [pow_succ, sq_abs] at e
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg x)]

omit [Fintype X] in
private theorem binary_exp (A : Finset (X × X)) (w : ℝ) (hw : 0 ≤ w)
    (h1 : w ≤ 1) (r a b : X) :
    indicatorScore w (cutArray A) r a b ≤ 1 - w/4 * localSupport (cutArray A) r a b +
      w/24 * triOsc (cutArray A r a) (cutArray A r b) (cutArray A a b) := by
  have ep := exp_local (w/4) (by rw [abs_of_nonneg (by positivity)]; linarith)
  have en := exp_local (-(w/4)) (by rw [abs_neg,abs_of_nonneg (by positivity)]; linarith)
  unfold indicatorScore localSupport triOsc cutArray
  split_ifs <;> norm_num <;> nlinarith [mul_le_mul_of_nonneg_left h1 hw]

theorem decay [Nonempty (Frame X)] (A : Finset (X × X))
    (ha : A ⊆ coords X) (hs : Symmetric (cutArray A))
    (w : ℝ) (hw : 0 ≤ w) (h1 : w ≤ 1) (t : Frame X) :
    average (fun σ : Equiv.Perm X => indicatorScore w (cutArray A)
      (frameAction σ t 0) (frameAction σ t 1) (frameAction σ t 2)) ≤
      Real.exp (-(w / (32 * ((coords X).card : ℝ))) * (min A.card (coords X \ A).card : ℕ)) := by
  let v := cutArray A
  let f := indicatorScore w v
  let g := fun r a b => triOsc (v r a) (v r b) (v a b)
  let T : ℝ := Fintype.card (Frame X)
  let L : ℝ := (coords X).card
  let q : ℝ := (min A.card (coords X \ A).card : ℕ)
  have ht : 0 < T := by unfold T; positivity
  have hl : 0 < L := by unfold L; exact_mod_cast coords_pos (X := X)
  have hu : tripleSum (fun _ _ _ : X => 1) = T := by
    rw [← sum_frames_eq_tripleSum]
    simp [T]
  have eq : average (fun σ : Equiv.Perm X =>
      f (frameAction σ t 0) (frameAction σ t 1) (frameAction σ t 2)) = tripleSum f / T := by
    unfold average T
    rw [← sum_frames_eq_tripleSum]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [mul_comm, mul_comm _ (Fintype.card (Equiv.Perm X) : ℝ)]
    exact frame_orbit_count (fun z => f (z 0) (z 1) (z 2)) t
  rw [eq]
  have hm : tripleSum f ≤ T - w/24 * triangleSum v := by
    have m := tripleSum_mono f (fun r a b => 1 - w/4 * localSupport v r a b + w/24 * g r a b)
      (fun r a b _ => binary_exp A w hw h1 r a b)
    rw [tripleSum_add,tripleSum_sub,tripleSum_smul,tripleSum_smul,hu] at m
    have cy : 3 * tripleSum (localSupport v) = tripleSum g := local_support_sum v hs
    change _ ≤ T - w/24 * tripleSum g
    linarith [congrArg (fun x => w*x) cy]
  apply le_trans _ (Real.add_one_le_exp _)
  apply (div_le_iff₀ ht).mpr
  apply hm.trans
  change T - w/24 * triangleSum v ≤ (-(w / (32 * L)) * q + 1) * T
  have half : 3*q*T ≤ 4*L*triangleSum v := mixed_fraction A ha hs
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left half hw]

end
end StickyStar
