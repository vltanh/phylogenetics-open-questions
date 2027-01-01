module

public import EditRadius.Bookends
public import EditRadius.Sections

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem Fences.bisect {W : Word} {A : Finset ℕ} {l m u : List Event} {i a b j h k : ℕ}
    (f : Fences W A l m u i a b j) (h1 : i ≤ h) (h2 : h ≤ a) (k1 : b ≤ k) (k2 : k ≤ j) :
    let X := write 0 W (l++m++u)
    let x := spot W i l h
    let y := spot W b (l++m) k
    x ≤ y ∧ y ≤ X.length ∧ X.take x = part W 0 h l ∧
      sl X x y = part W h k m ∧ X.drop y = part W k W.length u := by
  obtain ⟨hl, hm, hu⟩ := f.widen h1 h2 k1 k2
  have hh := h2.trans (f.ab.trans k1)
  have hw := k2.trans f.jw
  have lm := legal_join (Nat.zero_le _) f.ab (f.widen f.ia le_rfl le_rfl f.bj).1 f.hm
  have hx := spot_len h1 (hh.trans hw) f.hl
  have hy := spot_len k1 hw lm
  rw [part_join (Nat.zero_le _) hh hw hl hm, List.length_append] at hy
  have out := output_three hh hw hl hm hu
  dsimp only
  refine ⟨?_, ?_, slice_three out hx hy⟩
  · rw [hx, hy]
    exact Nat.le_add_right ..
  · rw [hy, out, List.length_append, List.length_append]
    exact Nat.le_add_right ..

theorem shortest_middle {W : Word} {A : Finset ℕ} {l m u : List Event} {h k : ℕ}
    (hh : h ≤ k) (hk : k ≤ W.length)
    (hl : legal h A 0 l) (hm : legal k A h m) (hu : legal W.length A k u)
    (opt : (l++m++u).length = lev W (write 0 W (l++m++u))) :
    lev (part W h k m) (sl W h k) = m.length := by
  rw [lev_symm]
  refine le_antisymm ((lev_iff ..).mpr (part_path hh hk hm)) ?_
  have left := part_path (Nat.zero_le _) (hh.trans hk) hl
  have right := part_path hk le_rfl hu
  have middle := (lev_iff (sl W h k) (part W h k m) _).mp le_rfl
  have full := (left.append middle).append right
  rw [sl_join W (Nat.zero_le _) hh, sl_join W (Nat.zero_le _) hk,
    show sl W 0 W.length = W by simp [sl], ← output_three hh hk hl hm hu] at full
  have bound := (lev_iff ..).mpr full
  rw [← opt, List.length_append, List.length_append] at bound
  omega

end EditRadius
