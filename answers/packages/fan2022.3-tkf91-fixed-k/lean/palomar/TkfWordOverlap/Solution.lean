module

public import TkfWordOverlap.Reconstruction
public import TkfWordOverlap.Probability

public section

open TkfWordOverlap Filter
open scoped BigOperators Topology

namespace TkfWordOverlapChallenge

variable {A I : Type}

theorem divergence_and_retained_reconstruct [Fintype A] [DecidableEq A]
    (a : A) (h : ℕ) (b c : WordBundle A I)
    (hd : ∀ i v, observedDivergence (observe (h + 1) b) i v =
      observedDivergence (observe (h + 1) c) i v)
    (heq : ∀ j, retainedCount a h b j = retainedCount a h c j) :
    observe (h + 1) b = observe (h + 1) c := by
  exact TkfWordOverlap.divergence_and_retained_reconstruct a h b c hd heq

theorem geometricWeight_normalized {A : Type} [Fintype A] (r : Rates A)
    (hsub : r.insertion < r.deletion) : HasSum (geometricWeight r) 1 := by
  exact TkfWordOverlap.geometricWeight_normalized r hsub

theorem geometricWeight_tail {A : Type} [Fintype A] (r : Rates A)
    (hsub : r.insertion < r.deletion) (b : ℕ) :
    HasSum (fun m => geometricWeight r (b + m)) ((r.insertion / r.deletion)^b) := by
  exact TkfWordOverlap.geometricWeight_tail r hsub b

theorem geometricWeight_mean {A : Type} [Fintype A] (r : Rates A)
    (hsub : r.insertion < r.deletion) :
    HasSum (fun m => geometricWeight r m * (m : ℝ))
      (r.insertion / (r.deletion - r.insertion)) := by
  exact TkfWordOverlap.geometricWeight_mean r hsub

theorem geometricWeight_scaled_mean {A : Type} [Fintype A] (r : Rates A)
    (hsub : r.insertion < r.deletion) :
    (r.deletion - r.insertion)^2 * (∑' m, geometricWeight r m * (m : ℝ)) =
      r.insertion * (r.deletion - r.insertion) := by
  exact TkfWordOverlap.geometricWeight_scaled_mean r hsub

theorem eventMass_tendsto_zero_of_comparison {p q err : ℕ → ℝ}
    (hq : ∀ n, 0 ≤ q n) (hp : Tendsto p atTop (𝓝 0))
    (he : Tendsto err atTop (𝓝 0))
    (bound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n in atTop, q n ≤ C * p n + err n + ε) :
    Tendsto q atTop (𝓝 0) := by
  exact TkfWordOverlap.eventMass_tendsto_zero_of_comparison hq hp he bound

end TkfWordOverlapChallenge
