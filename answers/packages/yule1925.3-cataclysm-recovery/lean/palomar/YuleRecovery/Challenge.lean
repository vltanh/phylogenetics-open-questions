import YuleRecovery.Defs

namespace YuleRecoveryChallenge
open YuleRecovery

theorem recovery_kernel (x p y z : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    geom x (1-p+p*geom y z) - geom x (1-p) =
      survival p x * geom (recoveryOdds p x y) z := by
  sorry

theorem survival_mass (x p : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - geom x (1-p) = survival p x := by
  sorry

theorem recovery_formula (M : (Odds → ℝ) → ℝ) (p y z c new : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    c * (M (fun x => geom x.1 (1-p+p*geom y z) - geom x.1 (1-p)) /
         M (fun x => 1 - geom x.1 (1-p))) + new =
    c * (M (fun x => survival p x.1 * geom (recoveryOdds p x.1 y) z) /
         M (fun x => survival p x.1)) + new := by
  sorry

theorem forgetting_bound (a b c d : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c) :
    |(c*a+d)-(c*b+d)| ≤ c := by
  sorry

end YuleRecoveryChallenge
