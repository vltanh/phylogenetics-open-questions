module

public import TypeFourteen.InverseDefs
public import TypeFourteen.MSC

@[expose] public noncomputable section
namespace TypeFourteenProof
open TypeFourteen


lemma triple_determinant (P : Spine) (i j : Fin 3) :
    (probe P).L i * (probe P).R j - (probe P).L j * (probe P).R i =
      ((probe P).R j - (probe P).R i) * (1-P.x) := by
  simp only [fun k => (triple_contrasts P k).1,fun k => (triple_contrasts P k).2]
  ring

/-- Theorem 8. Distinct inheritance values give the first internal survival by a ratio. -/
theorem distinct_inverse (P : Spine) (hp : physical P) (i j : Fin 3) (hn : P.z i ≠ P.z j) :
    (probe P).R j ≠ (probe P).R i ∧
      1-P.x = ((probe P).L i * (probe P).R j - (probe P).L j * (probe P).R i) /
        ((probe P).R j - (probe P).R i) := by
  have h : (probe P).R j ≠ (probe P).R i := by
    rw [(triple_contrasts P j).2, (triple_contrasts P i).2]
    intro he
    have h' := mul_right_cancel₀ (sub_pos.mpr hp.2.2.2.1.2).ne' he
    exact hn (by linarith)
  exact ⟨h,(eq_div_iff (sub_ne_zero.mpr h)).mpr
    ((mul_comm _ _).trans (triple_determinant P i j).symm)⟩

theorem flat_signal (P : Spine) (hn : P.near = 0) (hf : P.far = 2) (he : flat P) :
    shared P = P.z 0 ^ 2 * P.X * (1-P.k) ∧
    (probe P).J 1 2 - (probe P).J 0 2 = shared P * (1-P.x) := by
  rw [pair_contrast P 1 2 (by decide), pair_contrast P 0 2 (by decide),
    (triple_contrasts P 0).1, (triple_contrasts P 1).1]
  simp [shared,pairGap,hn,hf,sideFactor,pairCF,cf,he 1 0,he 2 0]
  constructor <;> ring

/-- Theorem 8. The homogeneous case uses the extra interval on the near side. -/
theorem flat_inverse (P : Spine) (hp : physical P) (hn : P.near = 0) (hf : P.far = 2)
    (he : flat P) :
    0 < shared P ∧ 1-P.x = ((probe P).J 1 2 - (probe P).J 0 2) / shared P := by
  have h : 0 < shared P := by
    rw [(flat_signal P hn hf he).1]
    exact mul_pos (mul_pos (pow_pos (hp.1 0).1 2) hp.2.1.1)
      (sub_pos.mpr hp.2.2.2.2.2.1.2)
  exact ⟨h,(eq_div_iff h.ne').mpr
    ((mul_comm _ _).trans (flat_signal P hn hf he).2.symm)⟩

lemma recover_x (P Q : Spine) (hp : physical P) (hq : physical Q)
    (hn : P.near = 0) (hf : P.far = 2) (e : readings P = readings Q) :
    P.x = Q.x := by
  have h := (Prod.mk.inj e).1
  by_cases ha : flat P
  · have hb : flat Q := by
      intro i j
      apply mul_right_cancel₀ (sub_pos.mpr hq.2.2.1.2).ne'
      rw [← (triple_contrasts Q i).1, ← (triple_contrasts Q j).1, ← h,
        (triple_contrasts P i).1, (triple_contrasts P j).1, ha i j]
    have hrev : probe (reverseSpine P) = probe (reverseSpine Q) :=
      (Prod.mk.inj (Prod.mk.inj e).2).1
    have hs : shared P = shared Q := (Prod.mk.inj (Prod.mk.inj e).2).2
    have hn' : Q.near = 0 := (orientation_determined P Q hp hq h).symm.trans hn
    have hf' : Q.far = 2 := (orientation_determined _ _ (reverse_physical P hp)
      (reverse_physical Q hq) hrev).symm.trans hf
    suffices 1-P.x = 1-Q.x by linarith
    rw [(flat_inverse P hp hn hf ha).2, (flat_inverse Q hq hn' hf' hb).2, h, hs]
  · unfold flat at ha
    push Not at ha
    obtain ⟨i,j,hij⟩ := ha
    have hh := triple_determinant P i j
    have hm := (distinct_inverse P hp i j hij).1
    rw [h] at hh hm
    rw [triple_determinant Q i j] at hh
    have := mul_left_cancel₀ (sub_ne_zero.mpr hm) hh.symm
    linarith

lemma recover_zy (P Q : Spine) (hp : physical P) (h : probe P = probe Q)
    (hx : P.x = Q.x) : P.z = Q.z ∧ P.y = Q.y := by
  have hz : P.z = Q.z := by
    funext i
    apply mul_right_cancel₀ (sub_pos.mpr hp.2.2.1.2).ne'
    rw [← (triple_contrasts P i).1, h, hx, (triple_contrasts Q i).1]
  refine ⟨hz,?_⟩
  suffices 1-P.y = 1-Q.y by linarith
  apply mul_left_cancel₀ (sub_pos.mpr (hp.1 0).2).ne'
  rw [← (triple_contrasts P 0).2, h, hz, (triple_contrasts Q 0).2]

lemma recover_near (P Q : Spine) (hp : physical P) (hn : P.near = Q.near)
    (h : probe P = probe Q) (hz : P.z = Q.z) (hy : P.y = Q.y) :
    P.X = Q.X ∧ P.k = Q.k := by
  have he (i j : Fin 3) (hi : i ≠ j) :
      P.X * sideFactor P.near P.k i j = Q.X * sideFactor P.near Q.k i j := by
    have hh : (probe P).J i j = (probe Q).J i j := by rw [h]
    rw [pair_contrast P i j hi, pair_contrast Q i j hi, ← h, ← hz, ← hy, ← hn] at hh
    have hu := mul_left_cancel₀ (neg_ne_zero.mpr (middle_minimum P hp i).1.ne') hh
    rw [mul_assoc, mul_assoc (P.z j) Q.X] at hu
    exact mul_left_cancel₀ (hp.1 j).1.ne' (add_right_cancel hu)
  obtain ⟨i,j,hi,hj,hij⟩ := (show ∀ k : Fin 3, ∃ i j, k ≠ i ∧ k ≠ j ∧ i ≠ j by decide) P.near
  have hx : P.X = Q.X := by simpa [sideFactor] using he P.near i hi
  refine ⟨hx, ?_⟩
  apply mul_left_cancel₀ hp.2.1.1.ne'
  simpa [sideFactor,hi,hj,← hx] using he i j hij

/-- Theorem 8. Exact effective parameter recovery with the isolated labels numbered 0 and 2. -/
theorem effective_injective (P Q : Spine) (hp : physical P) (hq : physical Q)
    (hn : P.near = 0) (hf : P.far = 2) (e : readings P = readings Q) :
    P = Q := by
  have hx := recover_x P Q hp hq hn hf e
  have h := (Prod.mk.inj e).1
  have hr : probe (reverseSpine P) = probe (reverseSpine Q) := (Prod.mk.inj (Prod.mk.inj e).2).1
  have hu := orientation_determined P Q hp hq h
  have hv : P.far = Q.far :=
    orientation_determined _ _ (reverse_physical P hp) (reverse_physical Q hq) hr
  obtain ⟨hz,hy⟩ := recover_zy P Q hp h hx
  obtain ⟨hX,hk⟩ := recover_near P Q hp hu h hz hy
  have hzr : (reverseSpine P).z = (reverseSpine Q).z := congrArg complement hz
  have hright : P.Y = Q.Y ∧ P.h = Q.h :=
    recover_near (reverseSpine P) (reverseSpine Q) (reverse_physical P hp) hv hr hzr hx
  cases P
  cases Q
  simp only [Spine.mk.injEq] at *
  exact ⟨hz,hX,hx,hy,hright.1,hu,hv,hk,hright.2⟩

end TypeFourteenProof
