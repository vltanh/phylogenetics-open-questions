module

public import RowBarrier.LongCounting

@[expose] public section
namespace RowBarrier

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma displacement_algebra (g d L p q x y u v r s wa wb m k : ℚ)
    (hg : 0 ≤ g) (hdg : d ≤ 2 * g) (hL : 0 ≤ L) (hpq : p ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hxu : x + u = p) (hyv : y + v = q) (hxyk : x + y ≤ k)
    (hA : 2 * g * u * r ≤ wa) (hB : 2 * g * v * s ≤ wb)
    (hM : m ≤ q * r + p * s) (hR : r + s ≤ L * k) :
    2 * g * L * p * q + min 0 (L * k * (2 * g * p - (2 * g - d) * q - 2 * g * k))
      ≤ wa + wb + 2 * g * L * p * q - (2 * g - d) * m := by
  have hk : 0 ≤ k := by linarith
  have hxk : 0 ≤ k - x := by linarith
  have hyk : 0 ≤ k - y := by linarith
  have h4 : 0 ≤ 4 * g - d := by linarith
  have h1 := mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hdg)
  have h2 : 0 ≤ 2 * g * (k - x) * r := by positivity
  have h3 : 0 ≤ 2 * g * (k - y) * s := by positivity
  have h4' : 0 ≤ (4 * g - d) * (q - p) * s :=
    mul_nonneg (mul_nonneg h4 (sub_nonneg.mpr hpq)) hs
  have hu : u = p - x := by linarith
  have hv : v = q - y := by linarith
  rw [hu] at hA
  rw [hv] at hB
  have hcore : 2 * g * L * p * q +
      (2 * g * p - (2 * g - d) * q - 2 * g * k) * (r + s) ≤
      wa + wb + 2 * g * L * p * q - (2 * g - d) * m := by
    nlinarith
  by_cases hC : 0 ≤ 2 * g * p - (2 * g - d) * q - 2 * g * k
  · have hz := mul_nonneg hC (add_nonneg hr hs)
    have hend : 0 ≤ L * k * (2 * g * p - (2 * g - d) * q - 2 * g * k) :=
      mul_nonneg (mul_nonneg hL hk) hC
    rw [min_eq_left hend]
    linarith
  · have hC' : 2 * g * p - (2 * g - d) * q - 2 * g * k ≤ 0 := le_of_not_ge hC
    have hz := mul_le_mul_of_nonpos_left hR hC'
    have hend : L * k * (2 * g * p - (2 * g - d) * q - 2 * g * k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hL hk) hC'
    rw [min_eq_right hend]
    nlinarith

theorem hom_budget_lower (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L : ℕ) (a : α → Finset ℕ) (b : β → Finset ℕ) (P Q : Finset ℕ)
    (ha : HasLength L a) (hb : HasLength L b) (hP : P.card = L) (hQ : Q.card = L)
    (hPQ : Disjoint P Q) (hpq : Fintype.card α ≤ Fintype.card β)
    (k : ℕ) (hk : rowChanges a b P Q ≤ k) :
    (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) +
      min 0 ((L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) k) ≤
      homScore g d a b := by
  have hxu : ((changedRows a P).card : ℚ) + ((frozenRows a P).card : ℚ) = Fintype.card α := by
    have h := row_partition a P
    exact_mod_cast (by omega : (changedRows a P).card + (frozenRows a P).card = Fintype.card α)
  have hyv : ((changedRows b Q).card : ℚ) + ((frozenRows b Q).card : ℚ) = Fintype.card β := by
    have h := row_partition b Q
    exact_mod_cast (by omega : (changedRows b Q).card + (frozenRows b Q).card = Fintype.card β)
  have hxyk : ((changedRows a P).card : ℚ) + ((changedRows b Q).card : ℚ) ≤ k := by
    exact_mod_cast hk
  have hRA := displacement_upper L a P ha
  have hRB := displacement_upper L b Q hb
  have hsum : displacement a P + displacement b Q ≤ (L : ℚ) * k := by
    have hmul := mul_le_mul_of_nonneg_left hxyk (by positivity : (0 : ℚ) ≤ L)
    nlinarith
  have h := displacement_algebra g d L (Fintype.card α) (Fintype.card β)
    (changedRows a P).card (changedRows b Q).card (frozenRows a P).card (frozenRows b Q).card
    (displacement a P) (displacement b Q) (withinScore g a) (withinScore g b) (homMatched a b) k
    hg hdg (by positivity) (by exact_mod_cast hpq) (by positivity) (by positivity)
    (displacement_nonneg a P) (displacement_nonneg b Q) hxu hyv hxyk
    (within_displacement_lower g hg L a P ha hP)
    (within_displacement_lower g hg L b Q hb hQ)
    (matching_displacement_upper a b P Q hPQ) hsum
  rw [homScore_decomposition g d L a b ha hb]
  have he : (L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) k =
      (L : ℚ) * k * (2 * g * (Fintype.card α : ℚ) -
        (2 * g - d) * (Fintype.card β : ℚ) - 2 * g * k) := by
    unfold increment drift
    ring
  have hb' : (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) =
      2 * g * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) := by
    unfold baseline
    ring
  rw [he, hb']
  exact h

theorem hom_global_lower (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L : ℕ) (a : α → Finset ℕ) (b : β → Finset ℕ)
    (ha : HasLength L a) (hb : HasLength L b) :
    d * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) ≤ homScore g d a b := by
  have hp (z : α × β) : ((a z.1 ∩ b z.2).card : ℚ) ≤ (L : ℚ) := by
    have h := (Finset.card_le_card (show a z.1 ∩ b z.2 ⊆ a z.1 from Finset.inter_subset_left)).trans_eq (ha z.1)
    exact_mod_cast h
  have hm : homMatched a b ≤ (L : ℚ) * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) := by
    have h := Finset.sum_le_sum (s := pairs α β) (fun z _ => hp z)
    simpa [homMatched, pairs_card, nsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using h
  have hM := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hdg)
  have hA : 0 ≤ withinScore g a := by
    unfold withinScore
    exact div_nonneg (Finset.sum_nonneg (fun z _ => samePair_nonneg g hg _ _)) (by norm_num)
  have hB : 0 ≤ withinScore g b := by
    unfold withinScore
    exact div_nonneg (Finset.sum_nonneg (fun z _ => samePair_nonneg g hg _ _)) (by norm_num)
  rw [homScore_decomposition g d L a b ha hb]
  nlinarith

end RowBarrier
