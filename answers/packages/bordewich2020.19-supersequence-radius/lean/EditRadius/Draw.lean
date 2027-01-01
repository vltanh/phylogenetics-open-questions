module

public import EditRadius.Occurrence
public import EditRadius.Relocate

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem draw_earlier {W : Word} {r i j : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : placed W r J i ss xs) (le : j ≤ i) (c : ℕ → ℕ) :
    draw W r J c j ss xs = sl W j i ++ draw W r J c i ss xs := by
  cases ss with
  | nil =>
    have hi := (placed_lengths h).2
    simpa only [draw,sl,List.take_length] using (sl_join W le hi).symm
  | cons s ss =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [placed] at h
      rw [draw,draw,←List.append_assoc,←List.append_assoc,sl_join W le h.1.1]

theorem shift_draw {W : Word} {r i x y k : ℕ} {J : Finset Start} {s : Slot}
    (hx : allowedStart W r J i k s x) (hy : allowedStart W r J i k s y)
    (le : x ≤ y) (c : ℕ) :
    sl W i x ++ pureSlot W r J k s c ++ sl W (x+s.width) (y+s.width) =
      sl W i y ++ pureSlot W r J k s c := by
  by_cases eq : x = y
  · subst y
    simp [sl]
  have sx := hx.2.1.2
  have sy := hy.2.1.2
  have mobile : s.mobile = true := by
    by_contra no
    rw [ite_eq_right no] at sx sy
    exact eq (sx.trans sy.symm)
  have active : freeAt J k s :=
    ⟨mobile,fun a ha => eq ((hx.2.2 a ha).trans (hy.2.2 a ha).symm)⟩
  rw [ite_eq_left mobile] at sx sy
  obtain ⟨hp,_,ax,_,xi,xj⟩ := sx
  obtain ⟨_,_,_,yb,yi,yj⟩ := sy
  have dup := period_span hp.1 hp.2.2 (edge_le ..) ax le
    ((Nat.le_add_right ..).trans yb) xi yi
  have tail := period_span hp.1 hp.2.2 (edge_le ..) (ax.trans (Nat.le_add_right _ _))
    (Nat.add_le_add_right le _) yb xj yj
  rw [Nat.add_sub_add_right] at tail
  rw [←sl_join W hx.1 le,dup,tail]
  simp only [pureSlot,periodAt,active,ite_true,motif,List.append_nil,List.append_assoc,
    copies_append,Nat.add_comm c]

/-- **Lemma 26** (`lem:canonical`). The word obtained from period powers is independent of the placement. -/
theorem draw_same {W : Word} {r i : ℕ} {J : Finset Start} {ss : List Slot} {xs ys : List ℕ}
    (hx : placed W r J i ss xs) (hy : placed W r J i ss ys) (c : ℕ → ℕ) :
    draw W r J c i ss xs = draw W r J c i ss ys := by
  induction ss generalizing i xs ys with
  | nil => simp [draw]
  | cons s ss ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        rw [placed] at hx hy
        wlog le : x ≤ y generalizing x y xs ys
        · exact (this y ys hy x xs hx (by omega)).symm
        have later := Nat.add_le_add_right le s.width
        rw [draw,draw,ih hx.2 (placed_earlier hy.2 later),draw_earlier hy.2 later,
          ←List.append_assoc,shift_draw hx.1 hy.1 le]

end EditRadius
