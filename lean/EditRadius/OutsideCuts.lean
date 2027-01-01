module

public import EditRadius.Outside

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem Outside.left_cut {W T : Word} {A : Finset ℕ} {l m u : List Event} {r a b y n : ℕ}
    (o : Outside W T A l m u r a b y) (t : Track (write 0 W (l++m++u)) T n)
    (size : (l++m++u).length ≤ r) (hn : n ≤ r) :
    let i := edge W r (a-G r)
    ∃ h, i ≤ h ∧ h ≤ edge W r a ∧
      ((spot W i l h = 0 ∧ y+(h-i) = 0) ∨ y+(h-i) = t.f (spot W i l h)) := by
  dsimp only
  by_cases short : a < G r
  · obtain ⟨hl, hy⟩ := o.left short
    refine ⟨_, le_rfl, o.f.ia, .inl ?_⟩
    simp [hl, hy, Nat.sub_eq_zero_of_le short.le, edge, spot, part, write, sl]
  have full := Nat.sub_add_cancel (le_of_not_gt short)
  obtain ⟨h, h1, h2, eq⟩ := t.common (k := a-G r) hn
    (by rw [full]; exact o.f.copies.1) o.copy o.f.jw (o.f.displacements size).1 o.band
    le_rfl (by rw [full]; exact o.f.ab.trans o.f.bj)
    (by rw [full]; exact (o.ab.trans o.last).trans (Nat.le_succ _))
  rw [full] at h2
  exact ⟨h, h1, h2, .inr (by simpa [spot] using eq.symm)⟩

theorem Outside.right_cut {W T : Word} {A : Finset ℕ} {l m u : List Event} {r a b y n : ℕ}
    (o : Outside W T A l m u r a b y) (t : Track (write 0 W (l++m++u)) T n)
    (size : (l++m++u).length ≤ r) (hn : n ≤ r) :
    let i := edge W r (a-G r)
    let d := edge W r (b+1)
    ∃ k, d ≤ k ∧ k ≤ edge W r (b+1+G r) ∧
      ((spot W d (l++m) k = (write 0 W (l++m++u)).length ∧ y+(k-i) = T.length) ∨
        y+(k-i) = t.f (spot W d (l++m) k)) := by
  dsimp only
  by_cases short : finalSeg W r < b+G r
  · obtain ⟨hu, hy⟩ := o.right short
    refine ⟨_, o.f.bj, le_rfl, .inl ⟨?_, hy⟩⟩
    have last : edge W r (b+1+G r) = W.length := by
      apply le_antisymm o.f.jw
      rw [← edge_last W r]
      exact edge_mono W r (by omega)
    have hl := (o.f.widen o.f.ia le_rfl le_rfl o.f.bj).1
    have lm := legal_join (Nat.zero_le _) o.f.ab hl o.f.hm
    rw [spot_len o.f.bj o.f.jw lm, last, hu, List.append_nil]
    simp [part, sl]
  obtain ⟨k, k1, k2, eq⟩ := t.common hn o.f.copies.2 o.copy o.f.jw
    (o.f.displacements size).2 o.band (o.f.ia.trans o.f.ab) le_rfl (by omega)
  exact ⟨k, k1, k2, .inr (by simpa [spot] using eq.symm)⟩

end EditRadius
