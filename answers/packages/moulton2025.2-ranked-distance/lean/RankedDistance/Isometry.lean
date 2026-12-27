module
public import RankedDistance.Greedy
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

variable {allowed : Chain n → Prop} {k : ℕ}

theorem Walk.bound (p : Walk allowed X k Y) : dist allowed X Y ≤ k :=
  Nat.sInf_le (s := {l | Walk allowed X l Y}) p

theorem Walk.minimum (p : Walk allowed X k Y) : Walk allowed X (dist allowed X Y) Y :=
  Nat.sInf_mem (s := {l | Walk allowed X l Y}) ⟨k,p⟩

theorem exact_length {n : ℕ} (X Y : Chain n) (v : tree X) (w : tree Y) :
    Walk tree X (flaws n (table X Y)) Y ∧
    ∀ k, Walk valid X k Y → flaws n (table X Y) ≤ k :=
  ⟨greedy_walk v w,fun _ => lower_bound v w⟩

theorem isometry {n : ℕ} (X Y : Chain n) (v : tree X) (w : tree Y) :
    dist valid X Y = dist tree X Y := by
  have e := greedy_walk v w
  exact le_antisymm e.minimum.ambient.bound
    (e.bound.trans (lower_bound v w e.ambient.minimum))

theorem distance_distortion {n : ℕ} (_hn : 2 ≤ n) (X Y : Chain n)
    (hx : tree X) (hy : tree Y) :
    dist valid X Y ≤ dist tree X Y ∧ dist tree X Y ≤ 4 * dist valid X Y := by
  rw [isometry X Y hx hy]
  omega

theorem near_hamming {n : ℕ} (_hn : 2 ≤ n) (X Y : Chain n) (hx : tree X) (hy : tree Y)
    (_bound : dist valid X Y ≤ hamming X Y + 1 ∨ dist tree X Y ≤ hamming X Y + 2) :
    dist valid X Y = dist tree X Y := isometry X Y hx hy

end RankedDistance
