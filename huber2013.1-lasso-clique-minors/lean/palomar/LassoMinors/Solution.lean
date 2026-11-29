import LassoMinors.Main

namespace LassoMinorsChallenge
open LassoMinors
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

theorem tree_exists_iff_connected (S : Finset α) :
    Nonempty (LassoTree G S) ↔ Connected G S := by
  exact LassoMinors.tree_exists_iff_connected S

theorem complete_model {S : Finset α} {k : ℕ} (hS : Connected G S)
    (hk : 0 < k) (M : CliqueModel G S k) :
    ∃ N : CliqueModel G S k, Covers N := by
  exact LassoMinors.complete_model hS hk M

theorem root_degree_iff_clique_model {S : Finset α} {k : ℕ}
    (hS : Connected G S) (hk : 2 ≤ k) :
    Nonempty (RootedLasso G S k) ↔ Nonempty (CliqueModel G S k) := by
  exact LassoMinors.root_degree_iff_clique_model hS hk

theorem root_spectrum_eq_minor_spectrum {S : Finset α} (hS : Connected G S) :
    RootSpectrum G S = MinorSpectrum G S := by
  exact LassoMinors.root_spectrum_eq_minor_spectrum hS

theorem root_degree_downward_closed {S : Finset α} {k m : ℕ}
    (hS : Connected G S) (hm : 2 ≤ m) (hmk : m ≤ k)
    (hT : Nonempty (RootedLasso G S k)) : Nonempty (RootedLasso G S m) := by
  exact LassoMinors.root_degree_downward_closed hS hm hmk hT

theorem local_root_can_move_to_global {A S : Finset α} {k : ℕ}
    (hS : Connected G S) (hAS : A ⊆ S) (hT : Nonempty (RootedLasso G A k)) :
    Nonempty (RootedLasso G S k) := by
  exact LassoMinors.local_root_can_move_to_global hS hAS hT

theorem maximum_root_degree_eq_hadwiger {S : Finset α} (hS : Connected G S)
    (hsize : 2 ≤ S.card) :
    sSup (RootSpectrum G S) = sSup (HadwigerSpectrum G S) := by
  exact LassoMinors.maximum_root_degree_eq_hadwiger hS hsize

theorem root_spectrum_eq_interval {S : Finset α} (hS : Connected G S)
    (hsize : 2 ≤ S.card) :
    RootSpectrum G S = Set.Icc 2 (sSup (HadwigerSpectrum G S)) := by
  exact LassoMinors.root_spectrum_eq_interval hS hsize

end LassoMinorsChallenge
