module
public import TraceDistortion.Defs

/-! Uniform row shifts and order-preserving compression. -/
@[expose] public noncomputable section
namespace TraceDistortion
open Finset

def numBelow (S : Finset ℕ) (a : ℕ) := (S.filter (· < a)).card

theorem below_lt {S : Finset ℕ} {a : ℕ} (h : a ∈ S) : numBelow S a < S.card := by
  exact card_lt_card ⟨filter_subset _ _,fun z => (lt_irrefl a) (mem_filter.mp (z h)).2⟩

theorem below_strict {S : Finset ℕ} {a b : ℕ} (h : a ∈ S) (g : a < b) :
    numBelow S a < numBelow S b := by
  apply card_lt_card
  constructor
  · exact fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,lt_trans (mem_filter.mp hz).2 g⟩
  intro y
  exact lt_irrefl a (mem_filter.mp (y (mem_filter.mpr ⟨h,g⟩))).2

theorem threshold_count (a b : ℕ) :
    (Finset.Ico (min a b) (max a b)).card = gap a b := by
  simp [gap]

theorem shift_count (K d : ℕ) :
    ((Finset.range K).filter fun a => a+d < K).card = K-d := by
  have sets : ((Finset.range K).filter fun a => a+d < K) = Finset.range (K-d) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [sets, Finset.card_range]

theorem ordered_shift {n r m K : ℕ} (I : Instance n r m) (t : Labels n)
    (s : Fin r → Fin K) (ht : Ordered I t) : Ordered I (shifted I t s) := by
  intro u v rows before
  simpa [shifted, rows] using Nat.add_lt_add_right (ht u v rows before) (s (I.row v)).val

theorem missed_weight (a b : ℕ) (w : ℚ) (hw : 0 ≤ w) :
    w - (if a=b then w else 0) ≤ w * gap a b := by
  by_cases h : a = b
  · simp [h, gap]
  · have hg : 1 ≤ gap a b := by unfold gap; omega
    have hq : (1:ℚ) ≤ gap a b := by exact_mod_cast hg
    simpa [h] using mul_le_mul_of_nonneg_left hq hw

theorem gap_cap (a b H : ℕ) (ha : a ≤ H) (hb : b ≤ H) (w : ℚ) (hw : 0 ≤ w) :
    w * gap a b ≤ (H : ℚ) * (w - (if a=b then w else 0)) := by
  by_cases h : a = b
  · simp [h, gap]
  · have hg : gap a b ≤ H := by unfold gap; omega
    have hq : (gap a b : ℚ) ≤ H := by exact_mod_cast hg
    simpa [h, mul_comm] using mul_le_mul_of_nonneg_left hq hw

theorem positive_part (K d : ℕ) : (K:ℚ) - d ≤ ((K-d:ℕ):ℚ) := by
  by_cases h : d ≤ K
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    have hd : (K:ℚ) ≤ d := by exact_mod_cast Nat.le_of_not_ge h
    simp; linarith

theorem potential_bound {n r m : ℕ} (I : Instance n r m) (t : Labels n)
    (K : ℕ) (hK : 0 < K) :
    total I / K - distortion I t / (K:ℚ)^2 ≤ potential I t K := by
  have hk : (0:ℚ) < K := by exact_mod_cast hK
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun e _ =>
    mul_le_mul_of_nonneg_left (positive_part K (edgeGap I t e)) (I.positive e).le)
  simp_rw [mul_sub] at hs
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hs
  unfold potential total distortion
  apply (le_div_iff₀ (sq_pos_of_pos hk)).2
  convert hs using 1; field_simp

private theorem count_above (K a b : ℕ) (hab : b ≤ a) (w : ℚ) :
    (∑ i : Fin K, ∑ j : Fin K, if a+i.val = b+j.val then w else 0) =
      w * ((K-gap a b : ℕ) : ℚ) := by
  have h (i : ℕ) : (∑ j : Fin K, if a+i = b+j.val then w else 0) =
      if i+(a-b) < K then w else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if a+i = b+j then w else 0)]
    have eq (j : ℕ) : a+i = b+j ↔ i+(a-b) = j := by omega
    simp_rw [eq]
    simp only [sum_ite_eq,mem_range]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i+(a-b) < K then w else 0),
    ←sum_filter,sum_const,shift_count,nsmul_eq_mul]
  simp [gap,hab,mul_comm]

private theorem count_both (K a b : ℕ) (w : ℚ) :
    (∑ i : Fin K, ∑ j : Fin K, if a+i.val = b+j.val then w else 0) =
      w * ((K-gap a b : ℕ) : ℚ) := by
  rcases le_total b a with h|h
  · exact count_above K a b h w
  rw [sum_comm]
  simpa only [eq_comm,gap,max_comm,min_comm] using count_above K b a h w

private theorem pair_sum {r K : ℕ} (i j : Fin r) (hne : i ≠ j) (g : Fin K → Fin K → ℚ) :
    (∑ s : Fin r → Fin K, g (s i) (s j)) * (K:ℚ)^2 =
    ∑ _ : Fin r → Fin K, ∑ a, ∑ b, g a b := by
  let f (p : (Fin r → Fin K) × Fin K × Fin K) :=
    ((Function.update (Function.update p.1 i p.2.1) j p.2.2),p.1 i,p.1 j)
  have hf : Function.Involutive f := by
    rintro ⟨s,a,b⟩
    simp only [f,Function.update_self,Function.update_of_ne hne,Prod.mk.injEq,and_true]
    funext k
    by_cases hi : k = i
    · subst k; simp [hne]
    by_cases hj : k = j
    · subst k; simp
    simp [hi,hj]
  have hh := Equiv.sum_comp (Function.Involutive.toPerm f hf)
    (fun p => g (p.2.1) (p.2.2))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  simp only [Function.Involutive.toPerm,Equiv.coe_fn_mk,f,Fintype.sum_prod_type,
    sum_const,card_univ,nsmul_eq_mul,←mul_sum] at hh
  simp only [sum_const,card_univ,nsmul_eq_mul]
  rw [←hh,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  ring

theorem shift_rounding {n r m : ℕ} (I : Instance n r m) (t : Labels n)
    (ht : Ordered I t) (K : ℕ) (hK : 0 < K) :
    ∃ s : Fin r → Fin K, Ordered I (shifted I t s) ∧ potential I t K ≤ score I (shifted I t s) := by
  have nh : Nonempty (Fin r → Fin K) := ⟨fun _ => ⟨0,hK⟩⟩
  have he : ∑ s : Fin r → Fin K, score I (shifted I t s) * (K:ℚ)^2 =
      ∑ _ : Fin r → Fin K, (∑ e, I.weight e * ((K - edgeGap I t e : ℕ) : ℚ)) := by
    unfold score shifted
    simp_rw [sum_mul]
    rw [sum_comm, sum_comm (f := fun (_ : Fin r → Fin K) e =>
      I.weight e * ((K-edgeGap I t e : ℕ):ℚ))]
    apply sum_congr rfl
    intro e _
    rw [←sum_mul]
    have h := pair_sum (I.row (I.left e)) (I.row (I.right e)) (I.different e).ne
      (fun a b : Fin K => if t (I.left e)+a.val = t (I.right e)+b.val then I.weight e else 0)
    simp_rw [count_both] at h
    exact h
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le univ_nonempty he.ge
  exact ⟨s,ordered_shift I t s ht,(div_le_iff₀ (by positivity : 0 < (K:ℚ)^2)).mpr hs⟩

theorem finite_width {n r m : ℕ} (I : Instance n r m) (t : Labels n)
    (D : ℕ) (hD : ∀ e, edgeGap I t e ≤ D) (K : ℕ) (hK : 0 < K) :
    ∃ k, 0 < k ∧ k ≤ max 1 (2*D) ∧ potential I t K ≤ potential I t k := by
  let k := max 1 (2*D)
  by_cases h : K ≤ k
  · exact ⟨K,hK,h,le_rfl⟩
  have hk : 0 < k := by unfold k; omega
  have gt := lt_of_not_ge h
  have gp : (0:ℚ) < k := by positivity
  have ke : (k:ℚ) < K := by exact_mod_cast gt
  refine ⟨k,hk,le_rfl,?_⟩
  unfold potential
  rw [div_le_div_iff₀ (by positivity) (by positivity),sum_mul,sum_mul]
  apply sum_le_sum
  intro e _
  have hd : 2*edgeGap I t e ≤ k := by have := hD e; unfold k; omega
  have hd' : 2*(edgeGap I t e:ℚ) ≤ k := by exact_mod_cast hd
  rw [Nat.cast_sub (show edgeGap I t e ≤ K by omega),
    Nat.cast_sub (show edgeGap I t e ≤ k by omega),mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (I.positive e).le
  have aux : 0 ≤ (K:ℚ)*k - edgeGap I t e * (K+(k:ℚ)) := by
    nlinarith [mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ (k:ℚ)+K)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ke.le) aux]

theorem mean_certificate {n r m : ℕ} (I : Instance n r m) (t : Labels n)
    (ht : Ordered I t) (K : ℕ) (hK : 0 < K) (half : 2*distortion I t ≤ total I*K) :
    ∃ s : Fin r → Fin K, total I / (2*(K:ℚ)) ≤ score I (shifted I t s) := by
  obtain ⟨s, _, hs⟩ := shift_rounding I t ht K hK
  refine ⟨s, le_trans ?_ ((potential_bound I t K hK).trans hs)⟩
  have hk : (0:ℚ) < K := by exact_mod_cast hK
  field_simp [ne_of_gt hk]; nlinarith

private theorem ranks_ordered {n r m : ℕ} (I : Instance n r m) : Ordered I (rank I) := by
  intro u v rows before
  apply card_lt_card
  constructor
  · intro z hz
    simp only [mem_filter,mem_univ,true_and] at *
    exact ⟨hz.1.trans rows,hz.2.trans before⟩
  intro h
  have := h (show u ∈ univ.filter (fun z => I.row z = I.row v ∧ z < v) by simp [rows,before])
  simp at this

private theorem ranks_lt {n r m : ℕ} (I : Instance n r m) (u : Fin n) :
    rank I u < lengthAt I (I.row u) := by
  apply card_lt_card
  constructor
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.1⟩
  intro h
  have := h (show u ∈ univ.filter (fun z => I.row z = I.row u) by simp)
  simp at this

theorem length_certificate {n r m : ℕ} (I : Instance n r m) (L : ℕ)
    (lengths : ∀ i, lengthAt I i ≤ L) (hL : 2 ≤ L) :
    ∃ s : Fin r → Fin (2*(L-1)), Ordered I (shifted I (rank I) s) ∧
      total I / (4*((L:ℚ)-1)) ≤ score I (shifted I (rank I) s) := by
  have hk : 0 < 2*(L-1) := by omega
  obtain ⟨s,ho,hs⟩ := shift_rounding I _ (ranks_ordered I) _ hk
  refine ⟨s,ho,?_⟩
  have hh : 2*distortion I (rank I) ≤ total I * (↑(2*(L-1) : ℕ):ℚ) := by
    unfold distortion total
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro e _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (I.positive e).le
    have hh (u) := lt_of_lt_of_le (ranks_lt I u) (lengths _)
    have hl := hh (I.left e)
    have hr := hh (I.right e)
    have h : 2 * edgeGap I (rank I) e ≤ 2*(L-1) := by unfold edgeGap gap; omega
    exact_mod_cast h
  have ub := (potential_bound I (rank I) _ hk).trans hs
  have g : (1:ℚ) < L := by exact_mod_cast (show 1 < L by omega)
  have eq : (↑(2*(L-1) : ℕ):ℚ) = 2*((L:ℚ)-1) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]; norm_num
  rw [eq] at hh ub
  apply le_trans _ ub
  have hp := sub_pos.mpr g
  field_simp
  nlinarith

theorem single_position {n r m : ℕ} (I : Instance n r m) (h : ∀ i, lengthAt I i ≤ 1) :
    Ordered I (fun _ => 0) ∧ score I (fun _ => 0) = total I := by
  constructor
  · intro u v rows before
    have two : ({u,v} : Finset (Fin n)) ⊆ Finset.univ.filter (fun z => I.row z = I.row v) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [rows]
    have hc := Finset.card_le_card two
    have ne := ne_of_lt before
    simp [ne] at hc
    have := h (I.row v)
    unfold lengthAt at this
    omega
  · simp [score, total]

end TraceDistortion
