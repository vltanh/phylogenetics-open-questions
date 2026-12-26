module
public import RankedDistance.Departure
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

theorem exit_bound {n : ℕ} (X Y Z : Chain n) (v : tree X) (w : tree Y)
    (u : valid Z) (a : ¬tree Z) (h : hamming Y Z = 1) :
    dist valid Y X ≤ dist valid Z X := by
  obtain ⟨_,l,e⟩ := interior w.1 u h
  have keep := leave_tree v w u a l e
  exact (greedy_walk v w).reverse.ambient.bound.trans
    (keep.length v (table_stairs v w) (shortest u v.1))

theorem convex {n : ℕ} (X Y Z : Chain n) (v : tree X) (w : tree Y)
    (u : valid Z) (h : dist valid X Z + dist valid Z Y = dist valid X Y) : tree Z := by
  suffices ∀ {V : Chain n} {k : ℕ}, Walk valid X k V →
      k + dist valid V Y ≤ dist valid X Y → tree V from this (shortest v.1 u) h.le
  intro V k p
  induction p with
  | nil => exact fun _ => v
  | @snoc k V Z p z m ih =>
    intro t
    have path := (Walk.snoc (Walk.nil p.last) z m).append (shortest z w.1)
    have b := path.bound
    have g := ih (by omega)
    by_contra a
    have d := exit_bound Y V Z w g z a m
    have e := (p.append (shortest g.1 w.1)).bound
    omega

end RankedDistance
