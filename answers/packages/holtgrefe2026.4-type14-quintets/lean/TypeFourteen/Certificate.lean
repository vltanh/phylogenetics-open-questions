module

public import TypeFourteen.Short

@[expose] public noncomputable section
namespace TypeFourteenProof
open TypeFourteen

private lemma others (p : Inheritance) (i j l : Fin 3) (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) :
    p (nextIdx i) * p (lastIdx i) = p j * p l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    norm_num [nextIdx, lastIdx] at * <;> ring

private def shift (P : Quintet) (i j l : Fin 3) : ℝ :=
  (1-P.z i)*P.z j*P.z l*P.X*(1-soloNear P i) -
    P.z i*(1-P.z j)*(1-P.z l)*P.Y*(1-soloFar P i)

private lemma centered (P : Quintet) (i j l : Fin 3) (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) :
    delta (smallData P) i - delta (smallData P) j =
      (smallData P).mixedGap i j * (P.z l * P.X + (1-P.z l) * P.Y) +
      (1-P.x) * (shift P i j l - shift P j i l) := by
  have h1 := others P.z i j l hij hil hjl
  have h2 := others P.z j i l hij.symm hjl hil
  have h3 := others (complement P.z) i j l hij hil hjl
  have h4 := others (complement P.z) j i l hij.symm hjl hil
  unfold complement at h3 h4
  rw [short_mixed]
  simp only [delta,smallData,addBackground,solo,shift,
    mul_assoc (1-P.z i) (P.z (nextIdx i)), mul_assoc (P.z i) (1-P.z (nextIdx i)),
    mul_assoc (1-P.z j) (P.z (nextIdx j)), mul_assoc (P.z j) (1-P.z (nextIdx j)),
    h1,h2,h3,h4]
  ring

private lemma shift_order (P : Quintet) (hp : validQ P) (i j l : Fin 3)
    (hij : i ≠ j) (ho : i = P.near ∨ j = P.far) :
    0 < shift P i j l - shift P j i l := by
  obtain ⟨hz,hX,_,hY,hk,hh,hne⟩ := hp
  have ha := mul_pos (mul_pos (mul_pos (sub_pos.mpr (hz i).2) (hz j).1) (hz l).1) hX.1
  have hb := mul_pos (mul_pos (mul_pos (hz j).1 (sub_pos.mpr (hz i).2))
    (sub_pos.mpr (hz l).2)) hY.1
  have h1 : j ≠ P.near := by rcases ho with e|e <;> grind
  have h2 : i ≠ P.far := by rcases ho with e|e <;> grind
  unfold shift soloNear soloFar
  simp only [ite_eq_right h1,ite_eq_right h2,sub_self,mul_zero,sub_zero,zero_sub,sub_neg_eq_add]
  rcases ho with hu|hv
  · rw [ite_eq_left hu]
    apply add_pos_of_pos_of_nonneg (mul_pos ha (sub_pos.mpr hk.2))
    apply mul_nonneg hb.le
    split
    · exact (sub_pos.mpr hh.2).le
    · simp
  · rw [ite_eq_left hv]
    apply add_pos_of_nonneg_of_pos _ (mul_pos hb (sub_pos.mpr hh.2))
    apply mul_nonneg ha.le
    split
    · exact (sub_pos.mpr hk.2).le
    · simp

theorem strict_drift (P : Quintet) (hp : validQ P) (i j : Fin 3) (hij : i ≠ j)
    (ho : i = P.near ∨ j = P.far) :
    min 0 ((smallData P).mixedGap i j) <
      delta (smallData P) i - delta (smallData P) j := by
  obtain ⟨l, hil, hjl⟩ := (show ∀ i j : Fin 3, ∃ l, i ≠ l ∧ j ≠ l by decide) i j
  rw [centered P i j l hij hil hjl]
  have ht := mul_pos (sub_pos.mpr hp.2.2.1.2) (shift_order P hp i j l hij ho)
  obtain ⟨hz,hX,_,hY,_⟩ := hp
  have ha := (hz l).1
  have hb := sub_pos.mpr (hz l).2
  have hl := add_pos (mul_pos ha hX.1) (mul_pos hb hY.1)
  have hu : P.z l * P.X + (1-P.z l) * P.Y < 1 := by
    linarith [mul_lt_mul_of_pos_left hX.2 ha, mul_lt_mul_of_pos_left hY.2 hb]
  rcases le_total 0 ((smallData P).mixedGap i j) with h|h
  · rw [min_eq_left h]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h hl.le) ht
  · rw [min_eq_right h]
    linarith [mul_le_mul_of_nonpos_left hu.le h]

theorem order_certificate (P : Quintet) (hp : validQ P) (i j : Fin 3) (hij : i ≠ j)
    (h : max 0 ((smallData P).mixedGap i j) ≤
      delta (smallData P) i - delta (smallData P) j) :
    i = P.near ∨ j = P.far := by
  by_contra hn
  have hrev := (show ∀ i j a b : Fin 3, i ≠ j → a ≠ b →
    ¬ (i = a ∨ j = b) → j = a ∨ i = b by decide)
    i j P.near P.far hij hp.2.2.2.2.2.2 hn
  have hr := strict_drift P hp j i hij.symm hrev
  rw [short_mixed] at h hr
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  rcases lt_or_ge 0 ((P.z j - P.z i)*(1-P.x)) with hs|hs
  · rw [min_eq_left hs.le] at hr
    linarith
  · rw [min_eq_right hs] at hr
    linarith

theorem stable_certificate (P : Quintet) (hp : validQ P) (i j : Fin 3) (hij : i ≠ j)
    (a b c d f g ε : ℝ)
    (ha : |a - (smallData P).first i| ≤ ε) (hb : |b - (smallData P).second i| ≤ ε)
    (hc : |c - (smallData P).first j| ≤ ε) (hd : |d - (smallData P).second j| ≤ ε)
    (hm : |(f-g) - (smallData P).mixedGap i j| ≤ 2*ε)
    (hobs : max (4*ε) (f-g+6*ε) ≤ (a-b)-(c-d)) :
    i = P.near ∨ j = P.far := by
  apply order_certificate P hp i j hij
  unfold delta
  rw [max_le_iff] at hobs ⊢
  rw [abs_le] at ha hb hc hd hm
  constructor <;> linarith

end TypeFourteenProof
