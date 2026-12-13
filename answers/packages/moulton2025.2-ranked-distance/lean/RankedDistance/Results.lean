module
public import RankedDistance.Defs
public section

namespace RankedDistance
open Finset
open scoped Classical BigOperators

theorem four_step_projection {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n)
    (hx : valid X) (hy : valid Y) (adj : hamming X Y = 1) :
    ∃ T U : Chain n, projection X T ∧ projection Y U ∧ dist tree T U ≤ 4 := by
  sorry

theorem distance_distortion {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n)
    (hx : tree X) (hy : tree Y) :
    dist valid X Y ≤ dist tree X Y ∧ dist tree X Y ≤ 4 * dist valid X Y := by
  sorry

theorem hamming_criterion {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n)
    (hx : valid X) (hy : valid Y) :
    dist valid X Y = hamming X Y ↔ mixed X Y := by
  sorry

theorem forced_neighbors {n : ℕ} (L L' C R R' : Cover n)
    (hC : ¬ partition C) (hL : partition L) (hL' : partition L')
    (hR : partition R) (hR' : partition R')
    (left : Step L C) (left' : Step L' C) (right : Step C R) (right' : Step C R')
    (hne : ∀ U ∈ L, U.Nonempty) (hne' : ∀ U ∈ L', U.Nonempty) :
    L = L' ∧ R = R' := by
  sorry

theorem near_hamming {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n) (hx : tree X) (hy : tree Y)
    (bound : dist valid X Y ≤ hamming X Y + 1 ∨ dist tree X Y ≤ hamming X Y + 2) :
    dist valid X Y = dist tree X Y := by
  sorry

theorem local_branching {n : ℕ} (C D : Cover n)
    (priv : ∀ A ∈ C, ∃ a ∈ A, ∀ H ∈ C, a ∈ H → H = A) :
    (Finset.univ.filter (fun M : Cover n => Step C M ∧ Step M D)).card ≤ 75 := by
  sorry

theorem excess_certificate {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n)
    (hx : valid X) (hy : valid Y) (s : ℕ) :
    dist valid X Y ≤ hamming X Y + s ↔ tiled X Y s := by
  sorry

end RankedDistance
