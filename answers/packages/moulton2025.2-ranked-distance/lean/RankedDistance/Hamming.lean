module
public import RankedDistance.Mixed
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

theorem paid.neighbors (h : valid X) (w : valid Y) (t : mixed X Y)
    (a b : Fin n) (e : b.val = a.val+1) : paid a.val b.val X Y 0 := by
  let I := window n a.val b.val
  have l : a ∈ I := in_window.mpr ⟨le_rfl,by omega⟩
  have r : b ∈ I := in_window.mpr ⟨by omega,le_rfl⟩
  have ne : a ≠ b := by omega
  have localize (Z : Chain n) (s : Step (Z a) (Z b)) : localPath I Z := by
    intro i x j y o
    have g := in_window.mp x
    have k := in_window.mp y
    have v : i = a := Fin.ext (by omega)
    have m : j = b := Fin.ext (by omega)
    rwa [v,m]
  have mem (i) (x : i ∈ I) : i = a ∨ i = b := by
    have := in_window.mp x
    omega
  have z : Step (X a) (Y b) ∨ Step (Y a) (X b) := by
    by_cases p : X a = Y a
    · left
      rw [p]
      exact w.2.2 _ _ e
    by_cases q : X b = Y b
    · left
      rw [← q]
      exact h.2.2 _ _ e
    exact t a b e p q
  rcases z with s|s
  · let Z := Function.update X b (Y b)
    have v := localize Z (by simpa [Z,ne] using s)
    apply paid.via h w v r l ne.symm
    · intro i _ j
      simp [Z,j]
    intro i k j
    rw [(mem i k).resolve_left j]
    simp [Z]
  let Z := Function.update X a (Y a)
  have v := localize Z (by simpa [Z,ne.symm] using s)
  apply paid.via h w v l r ne
  · intro i _ j
    simp [Z,j]
  intro i k j
  rw [(mem i k).resolve_right j]
  simp [Z]

theorem hamming_criterion {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n)
    (hx : valid X) (hy : valid Y) :
    dist valid X Y = hamming X Y ↔ mixed X Y := by
  refine ⟨mixed_of_min hx hy,fun t => le_antisymm ?_ (shortest hx hy).lower⟩
  have aux (p : ℕ) (l : p < n) : paid 0 p X Y 0 := by
    induction p with
    | zero => exact paid.initial hx hy
    | succ p ih =>
      exact (ih (by omega)).join
        (paid.neighbors hx hy t ⟨p,by omega⟩ ⟨p+1,l⟩ rfl) (show p < n by omega) (Nat.le_succ p)
  exact (aux (n-1) (by omega)).bound (by omega) hx hy

end RankedDistance
