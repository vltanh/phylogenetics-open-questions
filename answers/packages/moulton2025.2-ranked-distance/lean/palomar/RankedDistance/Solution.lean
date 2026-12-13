module
public import RankedDistance.Results
public section
namespace RankedDistanceChallenge
open Finset
open scoped Classical BigOperators
open RankedDistance

/-- Lemma 1, adjacent network chains expand to tree distance at most four. -/
theorem four_step_projection {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n)
    (hx : valid X) (hy : valid Y) (adj : hamming X Y = 1) :
    ∃ T U : Chain n, projection X T ∧ projection Y U ∧ dist tree T U ≤ 4 := by
  exact RankedDistance.four_step_projection hn X Y hx hy adj

/-- Theorem 2, two-sided comparison of the graph metrics on tree endpoints. -/
theorem distance_distortion {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n)
    (hx : tree X) (hy : tree Y) :
    dist valid X Y ≤ dist tree X Y ∧ dist tree X Y ≤ 4 * dist valid X Y := by
  exact RankedDistance.distance_distortion hn X Y hx hy

/-- Proposition 3, mixed-edge characterization of the Hamming lower bound. -/
theorem hamming_criterion {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n)
    (hx : valid X) (hy : valid Y) :
    dist valid X Y = hamming X Y ↔ mixed X Y := by
  exact RankedDistance.hamming_criterion hn X Y hx hy

/-- Lemma 4, partition neighbors of a single overlapping cover are unique. -/
theorem forced_neighbors {n : ℕ} (L L' C R R' : Cover n)
    (hC : ¬ partition C) (hL : partition L) (hL' : partition L')
    (hR : partition R) (hR' : partition R')
    (left : Step L C) (left' : Step L' C) (right : Step C R) (right' : Step C R')
    (hne : ∀ U ∈ L, U.Nonempty) (hne' : ∀ U ∈ L', U.Nonempty) :
    L = L' ∧ R = R' := by
  exact RankedDistance.forced_neighbors L L' C R R' hC hL hL' hR hR' left left' right right' hne hne'

/-- Theorem 5, isometry in the small-excess regime. -/
theorem near_hamming {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n) (hx : tree X) (hy : tree Y)
    (bound : dist valid X Y ≤ hamming X Y + 1 ∨ dist tree X Y ≤ hamming X Y + 2) :
    dist valid X Y = dist tree X Y := by
  exact RankedDistance.near_hamming hn X Y hx hy bound

/-- Lemma 6, constant size of a two-operation interval. -/
theorem local_branching {n : ℕ} (C D : Cover n)
    (priv : ∀ A ∈ C, ∃ a ∈ A, ∀ H ∈ C, a ∈ H → H = A) :
    (Finset.univ.filter (fun M : Cover n => Step C M ∧ Step M D)).card ≤ 75 := by
  exact RankedDistance.local_branching C D priv

/-- Theorem 7, decomposition into short intervals at regular anchors. -/
theorem excess_certificate {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n)
    (hx : valid X) (hy : valid Y) (s : ℕ) :
    dist valid X Y ≤ hamming X Y + s ↔ tiled X Y s := by
  exact RankedDistance.excess_certificate hn X Y hx hy s

end RankedDistanceChallenge
