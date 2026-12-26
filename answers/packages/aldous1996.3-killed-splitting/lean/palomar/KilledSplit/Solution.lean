module
public import KilledSplit.Survival
public noncomputable section

namespace KilledSplitChallenge
open KilledSplit

theorem constant_success (s : ℕ → ℝ) (r : ℝ) (hr : ∀ k, s k=r) (t : Tree) :
    success s t = r ^ forks t :=
  KilledSplit.constant_success s r hr t

theorem rotation_criterion (P : Tree → ℝ) (s : ℕ → ℝ) (hs : ∀ k, 0<s k)
    (left : ∀ k, P (.fork (.fork .leaf .leaf) (comb k)) ≠ 0)
    (right : ∀ k, P (.fork .leaf (.fork .leaf (comb k))) ≠ 0) :
    Preserved P s ↔ ∀ k, s k=s 0 :=
  KilledSplit.rotation_criterion P s hs left right

theorem rate_ratio (splitRate κ : ℕ → ℝ) (hSplit : ∀ k, 0<splitRate k) (hκ : ∀ k, 0≤κ k) (k : ℕ) :
    race (splitRate k) (κ k) = race (splitRate 0) (κ 0) ↔ κ k / splitRate k = κ 0 / splitRate 0 :=
  KilledSplit.rate_ratio splitRate κ hSplit hκ k

theorem comb_exception (P : Tree → ℝ) (s : ℕ → ℝ)
    (support : ∀ t, P t ≠ 0 → Spinal t) : Preserved P s :=
  KilledSplit.comb_exception P s support

theorem quartet_formula (s : ℕ → ℝ) (hs : ∀ k, 0<s k) (b : ℝ) (hb : 0<b) (hb' : b<1) :
    let c := Tree.fork .leaf .leaf
    let bal := success s (.fork c c)
    let unbal := success s (comb 3)
    b*bal / (b*bal+(1-b)*unbal) = tiltedBalance b (s 0) (s 1) :=
  KilledSplit.quartet_formula s hs b hb hb'

theorem split_intensities (x : ℝ) :
    2 * (1-x^3-(1-x)^3) = 3 * (1-x^2-(1-x)^2) :=
  KilledSplit.split_intensities x

theorem quartet_decreases (b a d κ : ℝ) (hb : 0<b) (hb' : b<1) (ha : 0<a)
    (had : a<d) (hk : 0<κ) : tiltedBalance b (race a κ) (race d κ) < b :=
  KilledSplit.quartet_decreases b a d κ hb hb' ha had hk

end KilledSplitChallenge
