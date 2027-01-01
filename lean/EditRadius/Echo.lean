module

public import EditRadius.Quiet

@[expose] public noncomputable section

namespace EditRadius

open Finset

structure Stretch (W X : Word) (i j x : ℕ) : Prop where
  bound : x + (j-i) ≤ X.length
  eq : sl X x (x+(j-i)) = sl W i j

theorem Stretch.inner {W X : Word} {i j x a b : ℕ} (s : Stretch W X i j x)
    (lo : i ≤ a) (ab : a ≤ b) (hi : b ≤ j) :
    Stretch W X a b (x+(a-i)) := by
  refine ⟨?_,?_⟩
  · have := s.bound
    omega
  · have h := congrArg (fun w => sl w (a-i) (b-i)) s.eq
    rw [sl_inner _ (by omega), sl_inner _ (by omega),
      Nat.add_sub_of_le lo,Nat.add_sub_of_le (lo.trans ab)] at h
    rw [show x+(a-i)+(b-a) = x+(b-i) by omega]
    exact h

theorem stretch_of_eq {W X u v : Word} {i j : ℕ} (hj : j ≤ W.length)
    (h : X = u ++ sl W i j ++ v) : Stretch W X i j u.length := by
  subst X
  have hl : (sl W i j).length = j-i := sl_length hj
  constructor
  · simp [hl]
  rw [sl_mid le_rfl (by omega)]
  rw [Nat.sub_self,Nat.add_sub_cancel_left,← hl]
  simp [sl]

theorem Track.echo {W X T : Word} {i j a b x y r n : ℕ} (t : Track X T n) (hn : n ≤ r)
    (hj : j ≤ W.length) (lo : i+D r ≤ a) (ab : a ≤ b) (hi : b+D r ≤ j)
    (sx : Stretch W X a b x) (st : Stretch W T i j y)
    (dx : a ≤ x+r ∧ x ≤ a+r) (dy : i ≤ y+2*r ∧ y ≤ i+2*r)
    (he : t.u x = t.u (x+(b-a))) :
    ∃ c, i ≤ c ∧ c+(b-a) ≤ j ∧ a < c+D r ∧ c < a+D r ∧
      sl W a b = sl W c (c+(b-a)) ∧
      ∀ d ≤ b-a, t.f (x+d) = y+(c+d-i) := by
  have within := hi.trans hj
  let c := i + t.f x - y
  have len := sx.bound
  have band := t.band (show x ≤ X.length by omega)
  have d : i ≤ c ∧ c+(b-a) ≤ j ∧ a < c+D r ∧ c < a+D r ∧ y+(c-i) = t.f x := by
    unfold c; unfold D at *
    omega
  obtain ⟨heq,hconst⟩ := t.exact_span (Nat.le_add_right x _) sx.bound he
  have slide (z) (hz : z ≤ b-a) : t.f (x+z) = y+(c+z-i) := by
    have := hconst (x+z) (by omega) (by omega)
    omega
  refine ⟨c,d.1,d.2.1,d.2.2.1,d.2.2.2.1,?_,slide⟩
  have partT := st.inner d.1 (Nat.le_add_right _ _) d.2.1
  rw [← sx.eq, heq, slide _ le_rfl, ← d.2.2.2.2]
  rw [show y+(c+(b-a)-i) = y+(c-i)+(c+(b-a)-c) by omega]
  exact partT.eq

end EditRadius
