module

public import ScanApprox.Block

@[expose] public section

open ScanApprox

namespace ScanApproxChallenge

variable {n : ℕ}

theorem canonical_extension_from_order (E : Arcs n) (hn : 0 < n)
    (hconn : Connected E Finset.univ) (σ : Order n) (hσ : Topological E σ) :
    ∃ T : TreeExtension E, Canonical T ∧ TreeWidth T = OrderScanwidth E σ := by
  exact ScanApprox.canonical_extension_from_order E hn hconn σ hσ

theorem order_scanwidth_le_cutwidth (E : Arcs n) (σ : Order n) :
    OrderScanwidth E σ ≤ OrderCutwidth E σ := by
  exact ScanApprox.order_scanwidth_le_cutwidth E σ

theorem scanwidth_le_directedCutwidth (E : Arcs n) (hn : 0 < n)
    (hconn : Connected E Finset.univ) (hdag : ∃ σ : Order n, Topological E σ) :
    Scanwidth E ≤ DirectedCutwidth E := by
  exact ScanApprox.scanwidth_le_directedCutwidth E hn hconn hdag

theorem halving_steps_le_log (sizes : ℕ → ℕ) (depth : ℕ) (hpos : 0 < sizes depth)
    (hhalf : ∀ i < depth, 2 * sizes (i + 1) ≤ sizes i) :
    depth ≤ Nat.log 2 (sizes 0) := by
  exact ScanApprox.halving_steps_le_log sizes depth hpos hhalf

theorem blockDegree (E : Arcs n) (hblock : BlockGraph E)
    (hdag : ∃ σ : Order n, Topological E σ) :
    MaxOutdegree E ≤ Scanwidth E ^ 2 := by
  exact ScanApprox.blockDegree E hblock hdag

theorem block_layout_of_linear_bound (α : ℕ → ℕ) (hstorage : StorageApprox α)
    (E : Arcs n) (hblock : BlockGraph E) (hdag : ∃ σ : Order n, Topological E σ)
    (hlinear : DirectedCutwidth E ≤ Scanwidth E +
      (Scanwidth E + MaxOutdegree E) * Nat.log 2 n) :
    ∃ (σ : Order n) (T : TreeExtension E),
      Topological E σ ∧ Canonical T ∧ TreeWidth T = OrderScanwidth E σ ∧
      TreeWidth T ≤ α n * LiftFactor n (Nat.sqrt n + 1) * Scanwidth E ∧
      TreeWidth T ≤ α n * LiftFactor n (MaxOutdegree E) * Scanwidth E := by
  exact ScanApprox.block_layout_of_linear_bound α hstorage E hblock hdag hlinear

end ScanApproxChallenge
