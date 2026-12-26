import YuleRecovery.Main

namespace YuleRecoveryChallenge
open YuleRecovery

theorem recovery_kernel (x p y z : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    geom x (1-p+p*geom y z) - geom x (1-p) =
      survival p x * geom (recoveryOdds p x y) z := by
  exact YuleRecovery.recovery_kernel x p y z hx hp hp1 hy hz hz1

theorem survival_mass (x p : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - geom x (1-p) = survival p x := by
  exact YuleRecovery.survival_mass x p hx hp hp1

theorem recovery_formula (M : (Odds → ℝ) → ℝ) (p y z c new : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    c * (M (fun x => geom x.1 (1-p+p*geom y z) - geom x.1 (1-p)) /
         M (fun x => 1 - geom x.1 (1-p))) + new =
    c * (M (fun x => survival p x.1 * geom (recoveryOdds p x.1 y) z) /
         M (fun x => survival p x.1)) + new := by
  exact YuleRecovery.recovery_formula M p y z c new hp hp1 hy hz hz1

theorem forgetting_bound (a b c d : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c) :
    |(c*a+d)-(c*b+d)| ≤ c := by
  exact YuleRecovery.forgetting_bound a b c d ha ha1 hb hb1 hc

end YuleRecoveryChallenge
