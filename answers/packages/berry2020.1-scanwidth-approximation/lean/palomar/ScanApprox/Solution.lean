module

public import ScanApprox.Main

@[expose] public section

namespace ScanApproxChallenge
open ScanApprox
variable {n : ℕ}


/-- Lemma 1. The two optimum widths are compared on the same DAG. -/
theorem linearComparison (E : Arcs n) (hn : 0 < n)
    (hconn : Connected E Finset.univ) (hdag : ∃ σ : Order n, Topological E σ) :
    Scanwidth E ≤ DirectedCutwidth E ∧
    DirectedCutwidth E ≤ Scanwidth E +
      (Scanwidth E + MaxOutdegree E) * Nat.log 2 n := by
  exact ScanApprox.linearComparison E hn hconn hdag

/-- Lemma 2. A single bridge meets the stated convention for a block. -/
theorem blockDegree (E : Arcs n) (hblock : BlockGraph E)
    (hdag : ∃ σ : Order n, Topological E σ) :
    MaxOutdegree E ≤ Scanwidth E ^ 2 := by
  exact ScanApprox.blockDegree E hblock hdag

/-- Theorem 3. Integral form of the two approximation bounds, conditional on the
specified Minimum Storage approximation guarantee. -/
theorem rootedApprox (α : ℕ → ℕ) (hmono : Monotone α) (hstorage : StorageApprox α)
    (E : Arcs n) (hroot : Rooted E) (hdag : ∃ σ : Order n, Topological E σ) :
    ∃ (σ : Order n) (T : TreeExtension E),
      Topological E σ ∧ Canonical T ∧ TreeWidth T = OrderScanwidth E σ ∧
      TreeWidth T ≤ α n * LiftFactor n (Nat.sqrt n + 1) * Scanwidth E ∧
      TreeWidth T ≤ α n * LiftFactor n (MaxOutdegree E) * Scanwidth E := by
  exact ScanApprox.rootedApprox α hmono hstorage E hroot hdag

end ScanApproxChallenge
