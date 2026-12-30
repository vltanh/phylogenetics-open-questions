module

public import TypeFourteen.ShortDefs

@[expose] public noncomputable section
namespace TypeFourteenProof
open TypeFourteen


theorem short_mixed (P : Quintet) (i j : Fin 3) :
    (smallData P).mixedGap i j = (P.z i - P.z j)*(1-P.x) := by
  by_cases h : i = j
  · simp [smallData,h]
  · simp [smallData,h,pairCF,cf]
    ring

theorem observed_tie (P : Quintet) (hp : validQ P) (i j : Fin 3) :
    (smallData P).mixedGap i j = 0 ↔ P.z i = P.z j := by
  rw [short_mixed, mul_eq_zero]
  simp [(sub_pos.mpr hp.2.2.1.2).ne',sub_eq_zero]

lemma solo_products (p : Inheritance) (i j : Fin 3) (h : p i = p j) :
    p (nextIdx i)*p (lastIdx i) = p (nextIdx j)*p (lastIdx j) := by
  fin_cases i <;> fin_cases j <;> norm_num [nextIdx,lastIdx] at * <;>
    simp only [h] <;> ring

theorem tied_delta (P : Quintet) (i j : Fin 3) (he : P.z i = P.z j) :
    delta (smallData P) i - delta (smallData P) j =
      (1-P.x) * ((1-P.z i)*P.z (nextIdx i)*P.z (lastIdx i)*P.X *
        (soloNear P j-soloNear P i) +
        P.z i*(1-P.z (nextIdx i))*(1-P.z (lastIdx i))*P.Y *
        (soloFar P i-soloFar P j)) := by
  have hl := solo_products P.z i j he
  have hr := solo_products (complement P.z) i j (by simp [complement,he])
  unfold complement at hr
  simp only [delta,smallData,addBackground]
  simp only [solo, mul_assoc (1-P.z j) (P.z (nextIdx j)),
    mul_assoc (P.z j) (1-P.z (nextIdx j)),← hl, ← hr]
  rw [← he]
  ring

private lemma strict_delta (P : Quintet) (hp : validQ P) (i j : Fin 3)
    (hij : i ≠ j) (he : P.z i = P.z j) (ho : i = P.near ∨ j = P.far) :
    delta (smallData P) j < delta (smallData P) i := by
  rw [← sub_pos, tied_delta P i j he]
  obtain ⟨hz,hX,hx,hY,hk,hh,hne⟩ := hp
  have ha := mul_pos (mul_pos (mul_pos (sub_pos.mpr (hz i).2)
    (hz (nextIdx i)).1) (hz (lastIdx i)).1) hX.1
  have hb := mul_pos (mul_pos (mul_pos (hz i).1 (sub_pos.mpr (hz (nextIdx i)).2))
    (sub_pos.mpr (hz (lastIdx i)).2)) hY.1
  have h1 : j ≠ P.near := by rcases ho with e|e <;> grind
  have h2 : i ≠ P.far := by rcases ho with e|e <;> grind
  apply mul_pos (sub_pos.mpr hx.2)
  unfold soloNear soloFar
  rw [ite_eq_right h1,ite_eq_right h2]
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

theorem tie_order (P : Quintet) (hp : validQ P) (i j : Fin 3)
    (hij : i ≠ j) (he : P.z i = P.z j) :
    delta (smallData P) j < delta (smallData P) i ↔ i = P.near ∨ j = P.far := by
  refine ⟨fun h => ?_, strict_delta P hp i j hij he⟩
  by_contra hn
  have hrev := (show ∀ i j a b : Fin 3, i ≠ j → a ≠ b →
    ¬ (i = a ∨ j = b) → j = a ∨ i = b by decide)
    i j P.near P.far hij hp.2.2.2.2.2.2 hn
  exact (strict_delta P hp j i (Ne.symm hij) he.symm hrev).not_gt h

theorem short_reversal (P Q : Quintet) (hp : validQ P) (hq : validQ Q)
    (hu : P.near = Q.far) (hv : P.far = Q.near)
    (i j : Fin 3) (hij : i ≠ j) (he : P.z i = P.z j) :
    smallData P ≠ smallData Q := by
  intro h
  have he' := (observed_tie Q hq i j).mp (by rw [← h]; exact (observed_tie P hp i j).mpr he)
  have heq := tie_order P hp i j hij he
  rw [h,tie_order Q hq i j hij he',← hu,← hv] at heq
  exact (show ∀ i j a b : Fin 3, i ≠ j → a ≠ b →
    ¬ ((i = b ∨ j = a) ↔ (i = a ∨ j = b)) by decide)
      i j P.near P.far hij hp.2.2.2.2.2.2 heq

end TypeFourteenProof
