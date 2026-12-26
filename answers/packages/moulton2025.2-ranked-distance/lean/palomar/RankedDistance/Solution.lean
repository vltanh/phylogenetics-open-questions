module
public import RankedDistance.Results
public section
namespace RankedDistanceChallenge
open Finset
open scoped Classical BigOperators
open RankedDistance

theorem exact_length {n : ℕ} (X Y : Chain n) (v : tree X) (w : tree Y) :
    Walk tree X (flaws n (table X Y)) Y ∧
    ∀ k, Walk valid X k Y → flaws n (table X Y) ≤ k :=
  RankedDistance.exact_length X Y v w

theorem isometry {n : ℕ} (X Y : Chain n) (v : tree X) (w : tree Y) :
    dist valid X Y = dist tree X Y :=
  RankedDistance.isometry X Y v w

theorem exit_bound {n : ℕ} (X Y Z : Chain n) (v : tree X) (w : tree Y)
    (u : valid Z) (a : ¬tree Z) (h : hamming Y Z = 1) :
    dist valid Y X ≤ dist valid Z X :=
  RankedDistance.exit_bound X Y Z v w u a h

theorem convex {n : ℕ} (X Y Z : Chain n) (v : tree X) (w : tree Y)
    (u : valid Z) (h : dist valid X Z + dist valid Z Y = dist valid X Y) : tree Z :=
  RankedDistance.convex X Y Z v w u h

theorem shortest {n : ℕ} {X Y : Chain n} (v : valid X) (w : valid Y) :
    Walk valid X (dist valid X Y) Y :=
  RankedDistance.shortest v w

theorem distance_distortion {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n)
    (hx : tree X) (hy : tree Y) :
    dist valid X Y ≤ dist tree X Y ∧ dist tree X Y ≤ 4 * dist valid X Y := by
  exact RankedDistance.distance_distortion hn X Y hx hy

theorem hamming_criterion {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n)
    (hx : valid X) (hy : valid Y) :
    dist valid X Y = hamming X Y ↔ mixed X Y := by
  exact RankedDistance.hamming_criterion hn X Y hx hy

theorem forced_neighbors {n : ℕ} (L L' C R R' : Cover n)
    (hC : ¬ partition C) (hL : partition L) (hL' : partition L')
    (hR : partition R) (hR' : partition R')
    (left : Step L C) (left' : Step L' C) (right : Step C R) (right' : Step C R')
    (hne : ∀ U ∈ L, U.Nonempty) (hne' : ∀ U ∈ L', U.Nonempty) :
    L = L' ∧ R = R' := by
  exact RankedDistance.forced_neighbors L L' C R R' hC hL hL' hR hR' left left' right right' hne hne'

theorem near_hamming {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n) (hx : tree X) (hy : tree Y)
    (bound : dist valid X Y ≤ hamming X Y + 1 ∨ dist tree X Y ≤ hamming X Y + 2) :
    dist valid X Y = dist tree X Y := by
  exact RankedDistance.near_hamming hn X Y hx hy bound

theorem local_branching {n : ℕ} (C D : Cover n)
    (priv : ∀ A ∈ C, ∃ a ∈ A, ∀ H ∈ C, a ∈ H → H = A) :
    (Finset.univ.filter (fun M : Cover n => Step C M ∧ Step M D)).card ≤ 75 := by
  exact RankedDistance.local_branching C D priv

theorem excess_certificate {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n)
    (hx : valid X) (hy : valid Y) (s : ℕ) :
    dist valid X Y ≤ hamming X Y + s ↔ tiled X Y s := by
  exact RankedDistance.excess_certificate hn X Y hx hy s

end RankedDistanceChallenge
