module
public import NetworkBalance.Paths
import all NetworkBalance.Defs
import all NetworkBalance.Verified
import all NetworkBalance.Paths

@[expose] public noncomputable section
namespace NetworkBalance
variable {k : ℕ}
local notation "V" => Fin (k+1)

@[simp] theorem bit_one : bit 1 = 0 := by simp [bit]
@[simp] theorem bit_zero : bit 0 = 0 := by simp [bit]
theorem bit_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bit (a / b) = bit a - bit b := by
  simp [bit, Real.log_div ha.ne' hb.ne', sub_div]

theorem H_map {α : Type} (s : Finset α) (f : α → ℝ) :
    H (s.toList.map f) = ∑ i ∈ s, -(f i) * bit (f i) := by
  simp [H, List.map_map, Function.comp_def]

private theorem reverse_local (g : Net k) (v : V) :
    visits g v * H ((parents g v).toList.map fun u => flow g u / visits g v) =
      visits g v * bit (visits g v) - ∑ u ∈ parents g v, flow g u * bit (flow g u) := by
  by_cases hv : v = 0
  · simp [hv,H]
  have hp := visits_pos g v
  rw [H_map, Finset.mul_sum]
  conv_rhs => lhs; lhs; rw [← incoming g hv]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [bit_div (flow_pos g hu) hp]
  field_simp
  ring

private theorem entropy_out (g : Net k) (u : V) :
    (∑ _ ∈ g.child u, flow g u * bit (flow g u)) =
      visits g u * bit (visits g u) - visits g u * bit (g.child u).card +
      (if u ∈ leaves g then -visits g u * bit (visits g u) else 0) := by
  by_cases h : (g.child u).card = 0
  · simp [leaves, Finset.card_eq_zero.mp h]
  have hc : (0:ℝ) < (g.child u).card := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [Finset.sum_const, nsmul_eq_mul, flow, bit_div (visits_pos g u) hc, ite_eq_right
    (by simpa only [leaves, Finset.mem_filter, Finset.mem_univ, true_and] using h)]
  field_simp
  ring

private theorem edge_sum (g : Net k) (f : V → ℝ) :
    (∑ v, ∑ u ∈ parents g v, f u) = ∑ u, ∑ _ ∈ g.child u, f u := by
  simp only [parents, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_filter]
  simp

theorem twoEntropySums (g : Net k) :
    R g = reverseSum g ∧ R g = forwardSum g - bTwo g := by
  unfold R
  rw [forward_entropy]
  refine ⟨?_, rfl⟩
  unfold reverseSum
  simp_rw [reverse_local]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), visits_root, bit_one, mul_zero,
      parents_root, Finset.sum_empty, sub_zero, sub_zero, Finset.sum_sub_distrib,
      edge_sum g (fun u => flow g u * bit (flow g u))]
  simp_rw [entropy_out]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter, bTwo, H_map]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, forwardSum]
  ring

theorem bit_strict : StrictMonoOn bit (Set.Ioi 0) := by
  intro x hx y _ hxy
  exact div_lt_div_of_pos_right (Real.log_lt_log hx hxy) (Real.log_pos (by norm_num))

theorem entropy_floor {α : Type} (s : Finset α) (p : α → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (ht : ∑ i ∈ s, p i = 1) :
    0 ≤ H (s.toList.map p) ∧ (H (s.toList.map p) = 0 ↔ s.card = 1) := by
  have hle (i : α) (hi : i ∈ s) : p i ≤ 1 :=
    (Finset.single_le_sum (f := p) (fun j hj => (hp j hj).le) hi).trans_eq ht
  have hn (i : α) (hi : i ∈ s) : 0 ≤ -p i * bit (p i) := by
    apply mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hp i hi).le)
    exact (bit_strict.monotoneOn (hp i hi) (by exact zero_lt_one) (hle i hi)).trans_eq bit_one
  rw [H_map]
  refine ⟨Finset.sum_nonneg hn, ?_⟩
  constructor
  · intro he
    have h : ∀ i ∈ s, p i = 1 := by
      intro i hi
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hn).mp he i hi
      by_contra hne
      have hlt := bit_strict (hp i hi) zero_lt_one (lt_of_le_of_ne (hle i hi) hne)
      rw [bit_one] at hlt
      exact (mul_pos_of_neg_of_neg (neg_lt_zero.mpr (hp i hi)) hlt).ne' h0
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one] at ht
    exact_mod_cast ht
  · intro he
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp he
    simp at ht
    simp [ht]

theorem entropy_ceiling {α : Type} (s : Finset α) (p : α → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (ht : ∑ i ∈ s, p i = 1) :
    H (s.toList.map p) ≤ bit s.card ∧
      (H (s.toList.map p) = bit s.card ↔ ∀ i j, i ∈ s → j ∈ s → p i = p j) := by
  have hne : s.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at ht
  have hc : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hne
  let u := (1:ℝ) / s.card
  have hu : 0 < u := by unfold u; positivity
  let gap (i : α) := u - p i - p i * Real.log (u / p i)
  have hgap (i : α) (hi : i ∈ s) : 0 ≤ gap i := by
    have ha := hp i hi
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu ha)) ha.le
    rw [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at h
    exact sub_nonneg.mpr h
  have htot : ∑ i ∈ s, gap i = Real.log 2 * (bit s.card - H (s.toList.map p)) := by
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    have eq (i : α) (hi : i ∈ s) : gap i = (u - p i) + (p i * Real.log s.card +
        Real.log 2 * (p i * bit (p i))) := by
      unfold gap bit
      rw [Real.log_div hu.ne' (hp i hi).ne']
      unfold u
      rw [one_div, Real.log_inv]
      field_simp
      ring
    rw [Finset.sum_congr rfl eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ht,
        ← Finset.mul_sum, H_map, show (s.card:ℝ) * u = 1 from mul_div_cancel₀ _ hc.ne']
    simp only [neg_mul, Finset.sum_neg_distrib, bit]
    field_simp
    ring
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf := Finset.sum_nonneg hgap
  rw [htot] at hf
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hf h2), ?_⟩
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at htot
    have h (i : α) (hi : i ∈ s) : p i = u := by
      have ha := hp i hi
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hgap).mp htot i hi
      by_contra hne'
      have hh := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hu ha)
        (fun e => hne' ((div_eq_one_iff_eq ha.ne').mp e).symm)) ha
      rw [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at hh
      exact (sub_pos.mpr hh).ne' hz
    exact fun i j hi hj => (h i hi).trans (h j hj).symm
  · intro he
    have hz : ∑ i ∈ s, gap i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have h := ht
      rw [Finset.sum_congr rfl (fun j hj => he j i hj hi), Finset.sum_const, nsmul_eq_mul] at h
      have heq : u = p i := by
        unfold u
        exact (div_eq_iff hc.ne').mpr (by rw [mul_comm, h])
      unfold gap
      rw [heq, div_self (hp i hi).ne', Real.log_one, mul_zero, sub_self, sub_zero]
    rw [htot] at hz
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h2.ne')).symm

def backward (g : Net k) (x y : V) : ℝ := flow g y / visits g x

private theorem back_pos (g : Net k) (x y : V) (h : y ∈ parents g x) :
    0 < backward g x y := div_pos (flow_pos g h) (visits_pos g x)

private theorem back_sum (g : Net k) (x : V) (h : x ≠ 0) :
    ∑ u ∈ parents g x, backward g x u = 1 := by
  unfold backward
  rw [← Finset.sum_div, incoming g h, div_self (visits_pos g x).ne']

theorem zeroExactlyTrees (g : Net k) :
    0 ≤ R g ∧ (R g = 0 ↔ IsTree g) := by
  rw [(twoEntropySums g).1]
  have h (x : V) (hx : x ∈ Finset.univ.erase (0 : V)) :=
    entropy_floor (parents g x) (backward g x) (back_pos g x) (back_sum g x (Finset.mem_erase.mp hx).1)
  have hn (x : V) (hx : x ∈ Finset.univ.erase (0 : V)) :
      0 ≤ visits g x * H ((parents g x).toList.map (backward g x)) :=
    mul_nonneg (visits_pos g x).le (h x hx).1
  refine ⟨Finset.sum_nonneg hn, ?_⟩
  change (∑ x ∈ Finset.univ.erase (0 : V), visits g x * H ((parents g x).toList.map
    (backward g x))) = 0 ↔ IsTree g
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro he x hx
    have hmem := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
    exact (h x hmem).2.mp ((mul_eq_zero.mp (he x hmem)).resolve_left (visits_pos g x).ne')
  · intro ht x hx
    rw [(h x hx).2.mpr (ht x (Finset.mem_erase.mp hx).1), mul_zero]

theorem sharpLocalBound (g : Net k) :
    R g ≤ reverseBound g ∧ (R g = reverseBound g ↔ EqualIncoming g) := by
  rw [(twoEntropySums g).1]
  have h (x : V) (hx : x ∈ Finset.univ.erase (0 : V)) :=
    entropy_ceiling (parents g x) (backward g x) (back_pos g x) (back_sum g x (Finset.mem_erase.mp hx).1)
  have hn (x : V) (hx : x ∈ Finset.univ.erase (0 : V)) :
      visits g x * H ((parents g x).toList.map (backward g x)) ≤
      visits g x * bit (parents g x).card :=
    mul_le_mul_of_nonneg_left (h x hx).1 (visits_pos g x).le
  refine ⟨Finset.sum_le_sum hn, ?_⟩
  change (∑ x ∈ Finset.univ.erase (0 : V), visits g x * H ((parents g x).toList.map
    (backward g x))) = ∑ x ∈ Finset.univ.erase (0 : V), visits g x * bit (parents g x).card ↔
    EqualIncoming g
  rw [Finset.sum_eq_sum_iff_of_le hn]
  constructor
  · intro he x i j hi hj
    by_cases hx : x = 0
    · simp [hx] at hi
    have hmem := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
    have hq := (h x hmem).2.mp (mul_left_cancel₀ (visits_pos g x).ne' (he x hmem))
    exact (div_left_inj₀ (visits_pos g x).ne').mp (hq i j hi hj)
  · intro hq x hx
    apply congrArg (visits g x * ·)
    apply (h x hx).2.mpr
    intro i j hi hj
    unfold backward
    rw [hq x i j hi hj]


end NetworkBalance
