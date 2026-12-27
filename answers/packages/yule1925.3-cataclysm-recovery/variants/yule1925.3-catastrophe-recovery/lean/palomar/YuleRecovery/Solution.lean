import YuleRecovery.Main

namespace YuleRecoveryChallenge
open YuleRecovery
noncomputable section

/-- Lemma 1 (range). -/
theorem geom_range (x z : ℝ) (hx : 0 ≤ x) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ geom x z ∧ geom x z ≤ 1 := by
  exact YuleRecovery.geom_range x z hx hz0 hz1

/-- Lemma 2 (thinning). -/
theorem thin_geom (p x z : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : 0 ≤ x) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    geom x (1 - p + p * z) - geom x (1 - p) =
      weight p x * geom (p * x) z := by
  exact YuleRecovery.thin_geom p x z hp hp1 hx hz0 hz1

/-- Lemma 3 (growth composition). -/
theorem compose_geom (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    geom x (geom y z) = geom (x + y + x * y) z := by
  exact YuleRecovery.compose_geom x y z hx hy hz0 hz1

/-- Theorem 1 (single-cohort recurrence). -/
theorem thin_growth (p x y z : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    geom x (1 - p + p * geom y z) - geom x (1 - p) =
      weight p x * geom (advance p x y) z := by
  exact YuleRecovery.thin_growth p x y z hp hp1 hx hy hz0 hz1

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
  exact YuleRecovery.recovery_pgf L B p y z hp hp1 hy hz0 hz1 hsub

/-- Theorem 3 (total mass). -/
theorem recovery_mass (L B : (Odds → ℝ) → ℝ) (p y : ℝ) (hp : 0 ≤ p) (hy : 0 ≤ y) :
    recover L B p y hp hy (fun _ => 1) =
      L (fun x => weight p x.val) * (1 + B (fun _ => 1)) := by
  exact YuleRecovery.recovery_mass L B p y hp hy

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
  exact YuleRecovery.recovery_normalized L B p y z hp hp1 hy hz0 hz1 hsub

end
end YuleRecoveryChallenge
