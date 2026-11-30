import YuleRecovery.Main

namespace YuleRecoveryChallenge
open YuleRecovery

theorem thin (k p z : ℝ) (hk : 0 ≤ k)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    G k (1 - p + p * z) - G k (1 - p) = W k p * G (k * p) z := by
  exact YuleRecovery.thin k p z hk hp hp1 hz hz1

theorem compose (k l z : ℝ) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    G k (G l z) = G (K k l) z := by
  exact YuleRecovery.compose k l z hk hl hz hz1

theorem survival (k p : ℝ) (hk : 0 ≤ k) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - G k (1 - p) = W k p := by
  exact YuleRecovery.survival k p hk hp hp1

theorem pulse_recover (k p l z : ℝ) (hk : 0 ≤ k) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hl : 0 ≤ l) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    G k (1 - p + p * G l z) - G k (1 - p) =
      W k p * G (K (k * p) l) z := by
  exact YuleRecovery.pulse_recover k p l z hk hp hp1 hl hz hz1

theorem mixture_recovery (E : (Odds → ℝ) → ℝ) (c J p l z : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hl : 0 ≤ l) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    c * E (fun k => G k.val (1 - p + p * G l z) - G k.val (1 - p)) /
        E (fun k => 1 - G k.val (1 - p)) + J =
    c * E (fun k => W k.val p * G (K (k.val * p) l) z) /
        E (fun k => W k.val p) + J := by
  exact YuleRecovery.mixture_recovery E c J p l z hp hp1 hl hz hz1

theorem memory_bound (c u v w : ℝ) (hc : 0 ≤ c) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    |(c * u + (1 - c) * v) - (c * w + (1 - c) * v)| ≤ c := by
  exact YuleRecovery.memory_bound c u v w hc hu hu1 hw hw1

end YuleRecoveryChallenge
