import YuleRecovery.Defs

namespace YuleRecovery

noncomputable section

/-- Lemma 1 (range). -/
theorem geom_range (x z : ℝ) (hx : 0 ≤ x) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ geom x z ∧ geom x z ≤ 1 := by
  have hmul := mul_nonneg hx (sub_nonneg.mpr hz1)
  have hd : 0 < 1 + x * (1 - z) := by linarith
  unfold geom
  exact ⟨div_nonneg hz0 hd.le, (div_le_iff₀ hd).2 (by linarith)⟩

/-- Lemma 2 (thinning). -/
theorem thin_geom (p x z : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : 0 ≤ x) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    geom x (1 - p + p * z) - geom x (1 - p) =
      weight p x * geom (p * x) z := by
  have hpz := mul_nonneg hp (sub_nonneg.mpr hz1)
  have hd0 : 0 < 1 + x * (1 - (1 - p + p * z)) := by
    have h : 0 ≤ 1 - (1 - p + p * z) := by linarith
    linarith [mul_nonneg hx h]
  have hd1 : 0 < 1 + x * (1 - (1 - p)) := by
    have h : 0 ≤ 1 - (1 - p) := by linarith
    linarith [mul_nonneg hx h]
  have hd2 : 0 < 1 + p * x := by linarith [mul_nonneg hp hx]
  have hd3 : 0 < 1 + (p * x) * (1 - z) := by
    linarith [mul_nonneg (mul_nonneg hp hx) (sub_nonneg.mpr hz1)]
  unfold geom weight
  field_simp [ne_of_gt hd0, ne_of_gt hd1, ne_of_gt hd2, ne_of_gt hd3] <;> ring

/-- Lemma 3 (growth composition). -/
theorem compose_geom (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    geom x (geom y z) = geom (x + y + x * y) z := by
  have hd : 0 < 1 + y * (1 - z) := by
    linarith [mul_nonneg hy (sub_nonneg.mpr hz1)]
  have hprod :
      (1 + y * (1 - z)) * (1 + x * (1 - geom y z)) =
        1 + (x + y + x * y) * (1 - z) := by
    unfold geom
    field_simp [ne_of_gt hd] <;> ring
  unfold geom
  rw [div_div]
  exact congrArg (fun d : ℝ => z / d) (by simpa only [geom] using hprod)

/-- Theorem 1 (single-cohort recurrence). -/
theorem thin_growth (p x y z : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    geom x (1 - p + p * geom y z) - geom x (1 - p) =
      weight p x * geom (advance p x y) z := by
  have hr := geom_range y z hy hz0 hz1
  rw [thin_geom p x (geom y z) hp hp1 hx hr.1 hr.2]
  simpa only [advance] using
    congrArg (fun v : ℝ => weight p x * v)
      (compose_geom (p * x) y z (mul_nonneg hp hx) hy hz0 hz1)

/-- Theorem 2 (all-cohort PGF). -/
theorem recovery_pgf (L B : (Odds → ℝ) → ℝ) (p y z : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hsub : L (fun x => geom x.val (1 - p + p * geom y z) -
        geom x.val (1 - p)) =
      L (fun x => geom x.val (1 - p + p * geom y z)) -
        L (fun x => geom x.val (1 - p))) :
    recover L B p y hp hy (fun x => geom x.val z) =
      L (fun x => geom x.val (1 - p + p * geom y z)) -
        L (fun x => geom x.val (1 - p)) +
        L (fun x => weight p x.val) * B (fun x => geom x.val z) := by
  have heq :
      (fun x : Odds => weight p x.val * geom (pushed p y hp hy x).val z) =
        (fun x : Odds => geom x.val (1 - p + p * geom y z) -
          geom x.val (1 - p)) := by
    funext x
    exact (thin_growth p x.val y z hp hp1 x.property hy hz0 hz1).symm
  unfold recover
  rw [heq, hsub]

/-- Theorem 3 (total mass). -/
theorem recovery_mass (L B : (Odds → ℝ) → ℝ) (p y : ℝ) (hp : 0 ≤ p) (hy : 0 ≤ y) :
    recover L B p y hp hy (fun _ => 1) =
      L (fun x => weight p x.val) * (1 + B (fun _ => 1)) := by
  simp only [recover, mul_one]
  ring

/-- Corollary 4 (normalized expected frequency). -/
theorem recovery_normalized (L B : (Odds → ℝ) → ℝ) (p y z : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hsub : L (fun x => geom x.val (1 - p + p * geom y z) -
        geom x.val (1 - p)) =
      L (fun x => geom x.val (1 - p + p * geom y z)) -
        L (fun x => geom x.val (1 - p))) :
    recover L B p y hp hy (fun x => geom x.val z) /
      recover L B p y hp hy (fun _ => 1) =
      (L (fun x => geom x.val (1 - p + p * geom y z)) -
        L (fun x => geom x.val (1 - p)) +
        L (fun x => weight p x.val) * B (fun x => geom x.val z)) /
      (L (fun x => weight p x.val) * (1 + B (fun _ => 1))) := by
  rw [recovery_pgf L B p y z hp hp1 hy hz0 hz1 hsub,
    recovery_mass L B p y hp hy]

end

end YuleRecovery
