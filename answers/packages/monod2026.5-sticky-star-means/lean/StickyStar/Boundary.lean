module

public import StickyStar.CutDefs
public import StickyStar.Sharp
public import StickyStar.Orbit

@[expose] public section
namespace StickyStar
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

open scoped Classical

private def toll (v : Array X) (a b c : X) :=
  if Active a b c then max 0 (v a b - v a c) else 0

private def charge (v : Array X) (p q : X × X) :=
  toll v p.1 p.2 q.1 + toll v q.1 p.1 q.2 +
    if p.1 = q.1 then toll v p.1 p.2 q.2 else 0

omit [Fintype X] [DecidableEq X] in
private theorem toll_nn (v : Array X) (a b c : X) : 0 ≤ toll v a b c := by
  unfold toll; split <;> simp

omit [Fintype X] in
private theorem charge_nn (v : Array X) (p q : X × X) : 0 ≤ charge v p q := by
  unfold charge
  exact add_nonneg (add_nonneg (toll_nn ..) (toll_nn ..))
    (by split <;> [apply toll_nn; exact le_rfl])

omit [Fintype X] [DecidableEq X] in
private theorem toll_bound (v : Array X) {a b c : X} (ab : a ≠ b) (ac : a ≠ c) :
    v a b - v a c ≤ toll v a b c := by
  by_cases h : b = c
  · subst b
    simpa using toll_nn v a c c
  simp [toll,Active,ab,ac,h]

omit [Fintype X] in
private theorem via (v : Array X) (hs : Symmetric v) {a b c d : X}
    (ab : a ≠ b) (cd : c ≠ d) :
    v a b - v c d ≤ charge v (a,b) (c,d) := by
  by_cases h : a = c
  · subst c
    simp only [charge,ite_true]
    linarith [toll_nn v a b a,toll_nn v a a d,toll_bound v ab cd]
  · simp only [charge,ite_eq_right h,add_zero]
    linarith [toll_bound v ab h,toll_bound v (Ne.symm h) cd,hs a c]

private theorem total_charge (v : Array X) (hs : Symmetric v) :
    3 * (∑ p, ∑ q, charge v p q) =
      (2*(Fintype.card X : ℝ)+1) * triangleSum v := by
  let n : ℝ := Fintype.card X
  let Z := ∑ r, rowCost v r
  have fst : (∑ p : X × X, ∑ q : X × X, toll v p.1 p.2 q.1) = n * Z := by
    simp only [Fintype.sum_prod_type, sum_const,card_univ,nsmul_eq_mul, ← mul_sum]
    rfl
  have snd : (∑ p : X × X, ∑ q : X × X, toll v q.1 p.1 q.2) = n * Z := by
    rw [sum_comm]
    simp only [Fintype.sum_prod_type, sum_const,card_univ,nsmul_eq_mul, ← mul_sum]
    unfold Z rowCost
    congr 1
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    rfl
  have diag : (∑ p : X × X, ∑ q : X × X,
      if p.1 = q.1 then toll v p.1 p.2 q.2 else 0) = Z := by
    simp only [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    rw [sum_eq_single a]
    · simp
      rfl
    · intro c _ h
      simp [h.symm]
    · simp
  simp only [charge,sum_add_distrib]
  rw [fst,snd,diag,triangle_rows v hs]
  unfold n Z
  ring

theorem boundary (A : Finset (X × X)) (ha : A ⊆ coords X) (hs : Symmetric (cutArray A)) :
    3 * A.card * (((coords X \ A).card) : ℝ) ≤
      (2 * (Fintype.card X : ℝ)+1) * triangleSum (cutArray A) := by
  let v := cutArray A
  rw [← total_charge _ hs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ = ∑ _ ∈ A, ∑ _ ∈ coords X \ A, (1 : ℝ) := by simp
    _ ≤ ∑ p ∈ A, ∑ q ∈ coords X \ A, charge v p q := by
      apply sum_le_sum
      rintro ⟨a,b⟩ ab
      apply sum_le_sum
      rintro ⟨c,d⟩ cd
      obtain ⟨h,g⟩ := mem_sdiff.mp cd
      have e : a ≠ b := by simpa [coords] using ha ab
      have f : c ≠ d := by simpa [coords] using h
      simpa only [cutArray,ite_eq_left ab,ite_eq_right g,sub_zero] using via _ hs e f
    _ ≤ _ := by
      apply le_trans (b := ∑ p ∈ A, ∑ q, charge v p q)
      · exact sum_le_sum fun p _ =>
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ => charge_nn v p q
      · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ =>
          sum_nonneg fun q _ => charge_nn v p q

theorem coords_card (X : Type*) [DecidableEq X] [Fintype X] :
    (coords X).card = Fintype.card X * (Fintype.card X - 1) := by
  have eq : coords X = (univ : Finset X).offDiag := by
    ext i
    simp [coords]
  rw [eq, offDiag_card,card_univ,Nat.mul_sub, Nat.mul_one]

theorem coords_pos [Nonempty (Frame X)] : 0 < (coords X).card := by
  obtain ⟨t⟩ := ‹Nonempty (Frame X)›
  exact card_pos.mpr ⟨(t 0,t 1), by simp [coords]⟩

theorem mixed_fraction [Nonempty (Frame X)] (A : Finset (X × X))
    (ha : A ⊆ coords X) (hs : Symmetric (cutArray A)) :
    3 * (min A.card (coords X \ A).card : ℕ) * (Fintype.card (Frame X) : ℝ) ≤
      4 * ((coords X).card : ℝ) * triangleSum (cutArray A) := by
  let L : ℝ := (coords X).card
  let k : ℝ := A.card
  let j : ℝ := (coords X \ A).card
  let q : ℝ := (min A.card (coords X \ A).card : ℕ)
  let m : ℝ := ((Fintype.card X - 2 : ℕ) : ℝ)
  let n : ℝ := Fintype.card X
  let S := triangleSum (cutArray A)
  have hsum : L = k + j := by
    unfold k j L
    rw [card_sdiff_of_subset ha, Nat.cast_sub (card_le_card ha)]
    ring
  have hq : q * L ≤ 2 * k * j := by
    have qk : q ≤ k := by unfold q k; exact_mod_cast min_le_left A.card (coords X \ A).card
    have qj : q ≤ j := by unfold q j; exact_mod_cast min_le_right A.card (coords X \ A).card
    rw [hsum]
    nlinarith [mul_le_mul_of_nonneg_right qk (show 0 ≤ j by unfold j; positivity),
      mul_le_mul_of_nonneg_right qj (show 0 ≤ k by unfold k; positivity)]
  have hsiz : (2*n+1)*m ≤ 2*L := by
    obtain ⟨t⟩ := ‹Nonempty (Frame X)›
    have nt : 3 ≤ Fintype.card X := by simpa using Fintype.card_le_of_embedding t
    unfold n m L
    rw [coords_card,Nat.cast_mul,Nat.cast_sub (show 2 ≤ Fintype.card X by omega),
      Nat.cast_sub (show 1 ≤ Fintype.card X by omega)]
    push_cast
    nlinarith [(show (0:ℝ) ≤ Fintype.card X by positivity)]
  have he : (Fintype.card (Frame X) : ℝ) = L * m := by
    rw [frame_card]; unfold L m; rw [coords_card, Nat.cast_mul]
  rw [he]
  change 3*q*(L*m) ≤ 4*L*S
  have e : 3*k*j ≤ (2*n+1)*S := boundary A ha hs
  calc
    _ = 3*(q*L)*m := by ring
    _ ≤ 3*(2*k*j)*m := by gcongr
    _ = 2*(3*k*j)*m := by ring
    _ ≤ 2*((2*n+1)*S)*m := by gcongr
    _ = 2*((2*n+1)*m)*S := by ring
    _ ≤ 2*(2*L)*S := by gcongr; exact triangleSum_nonneg _
    _ = _ := by ring

end
end StickyStar
