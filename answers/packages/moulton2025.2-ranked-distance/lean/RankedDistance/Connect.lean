module
public import RankedDistance.Extend
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

variable {Z : Chain n} {r k : ℕ}

def joined (X Y : Chain n) := ∃ k, Walk valid X k Y

theorem joined.trans (p : joined X Y) (q : joined Y Z) : joined X Z := by
  obtain ⟨_,i⟩ := p
  obtain ⟨_,j⟩ := q
  exact ⟨_,i.append j⟩

theorem rotate_chain (v : valid X) (h : r+2 < n)
    (ih : ∀ Y Z : Chain n, valid Y → valid Z → agreeTo (r+1) Y Z → joined Y Z)
    (t : moves (levelAt X r) (levelAt X (r+1)) C) :
    ∃ Y, valid Y ∧ agreeTo r X Y ∧ levelAt Y (r+1) = C ∧ joined X Y := by
  induction t with
  | refl => exact ⟨X,v,fun _ _ => rfl,rfl,0,.nil v⟩
  | tail _ f step =>
    obtain ⟨Y,u,a,e,p⟩ := step
    rw [← e,a _ le_rfl] at f
    obtain ⟨U,Z,w,z,m,s,q,d⟩ := force_turn u h f
    refine ⟨Z,z,fun i l => (a i l).trans (s i l),q,p.trans ((ih _ _ u w m).trans ?_)⟩
    rcases d with rfl|d
    · exact ⟨0,.nil w⟩
    exact ⟨1,.snoc (.nil w) z d⟩

theorem connected_prefix (k : ℕ) (r : ℕ) (e : n ≤ r+k)
    (h : r < n) (X Y : Chain n) (v : valid X) (w : valid Y)
    (p : agreeTo r X Y) : joined X Y := by
  induction k generalizing r X Y with
  | zero => omega
  | succ k ih =>
    by_cases g : r+2 < n
    · have t (U V : Chain n) (a : valid U) (b : valid V)
          (m : agreeTo (r+1) U V) := ih (r+1) (by omega) (by omega) U V a b m
      have l : r+1 < n := by omega
      have s := w.move l
      rw [← p r le_rfl] at s
      obtain ⟨Z,z,d,q,b⟩ :=
        rotate_chain v g t (turn_connected (v.info h).1 (v.move l) s)
      refine b.trans (t Z Y z w ?_)
      intro j u
      rcases Nat.eq_or_lt_of_le u with rfl|u
      · exact q
      exact (d j (by omega)).symm.trans (p j (by omega))
    have a : X = Y := by
      apply tree.eq_layers
      intro j m
      by_cases u : j ≤ r
      · exact p j u
      exact (v.top (by omega)).trans (w.top (by omega)).symm
    subst Y
    exact ⟨0,.nil v⟩

theorem shortest (v : valid X) (w : valid Y) :
    Walk valid X (dist valid X Y) Y := by
  by_cases u : 0 < n
  · have p : agreeTo 0 X Y := by
      intro j t
      rw [Nat.eq_zero_of_le_zero t,v.base u,w.base u]
    obtain ⟨_,a⟩ := connected_prefix n 0 (by omega) u X Y v w p
    exact a.minimum
  have : X = Y := tree.eq_layers (by intro i h;omega)
  subst Y
  exact (Walk.nil v).minimum

end RankedDistance
