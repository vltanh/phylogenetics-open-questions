module

public import EditRadius.Schedule

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem same (x : Word) : lev x x = 0 :=
  Nat.eq_zero_of_le_zero ((lev_iff ..).mpr (Path.refl x 0))

private theorem whole {X T : Word} {n : ℕ} (t : Track X T n) (b : ℕ) (h : b ≤ X.length) :
    lev X T ≤ n := by
  have p := (t.left b h).append (t.right b h)
  rw [List.take_append_drop, List.take_append_drop, Nat.add_sub_of_le (t.lim b h).2] at p
  exact (lev_iff ..).mpr p

theorem Track.sections {X T : Word} {n a b i j : ℕ} (t : Track X T n)
    (hab : a ≤ b) (hb : b ≤ X.length)
    (hl : (a = 0 ∧ i = 0) ∨ i = t.f a) (hr : (b = X.length ∧ j = T.length) ∨ j = t.f b) :
    i ≤ j ∧ j ≤ T.length ∧ lev (X.take a) (T.take i) + lev (sl X a b) (sl T i j) +
      lev (X.drop b) (T.drop j) ≤ n := by
  have ha := hab.trans hb
  rcases hl with ⟨rfl,rfl⟩|rfl <;> rcases hr with ⟨rfl,rfl⟩|rfl
  · simpa [sl,same] using whole t _ hb
  · have h := ((lev_iff ..).mpr (t.left _ hb))
    have g := ((lev_iff ..).mpr (t.right _ hb))
    have lim := t.lim _ hb
    simp only [sl,List.take_zero,List.drop_zero,same,zero_add]
    omega
  · have h := ((lev_iff ..).mpr (t.left _ ha))
    have g := ((lev_iff ..).mpr (t.right _ ha))
    have lim := t.lim _ ha
    simp only [sl,List.take_length,List.drop_length,same,add_zero]
    omega
  · obtain ⟨f,u,m⟩ := t.between a b hab hb
    exact ⟨f,(t.lim b hb).1, le_trans (Nat.add_le_add
      (Nat.add_le_add ((lev_iff ..).mpr (t.left _ ha)) ((lev_iff ..).mpr m))
      ((lev_iff ..).mpr (t.right _ hb))) (by have := t.lim b hb; omega)⟩

theorem Track.replacing {X T : Word} {n a b i j : ℕ} (t : Track X T n)
    (hab : a ≤ b) (hb : b ≤ X.length)
    (hl : (a = 0 ∧ i = 0) ∨ i = t.f a) (hr : (b = X.length ∧ j = T.length) ∨ j = t.f b) :
    lev (X.take a ++ sl T i j ++ X.drop b) T + lev (sl X a b) (sl T i j) ≤ n := by
  obtain ⟨hij,_,h⟩ := t.sections hab hb hl hr
  have bound := lev_append (X.take a ++ sl T i j) (T.take i ++ sl T i j) (X.drop b) (T.drop j)
  rw [sl_cut hij] at bound
  have mid := lev_append (X.take a) (T.take i) (sl T i j) (sl T i j)
  rw [same,add_zero] at mid
  omega

theorem slice_three {X u v w : Word} {i j : ℕ} (h : X = u++v++w)
    (hi : i = u.length) (hj : j = u.length + v.length) :
    X.take i = u ∧ sl X i j = v ∧ X.drop j = w := by
  subst X i j
  have e : (u++v).length = u.length + v.length := List.length_append
  rw [←e]
  simp [sl, List.drop_take]

end EditRadius
