import NonnegativeOLS.Defs
open scoped BigOperators
namespace NonnegativeOLS

theorem block_zero {ι : Type*} [DecidableEq ι] (b : Block ι) :
    ∀ i ∈ b.pos ∪ b.zero, ∀ j ∈ b.pos ∪ b.zero, b.R i j = 0 := by
  have hpMem (i) (hi : i ∈ b.pos) : i ∈ b.pos ∪ b.zero :=
    Finset.mem_union.mpr (Or.inl hi)
  have hzMem (i) (hi : i ∈ b.zero) : i ∈ b.pos ∪ b.zero :=
    Finset.mem_union.mpr (Or.inr hi)
  have hpp : ∀ p ∈ b.pos, ∀ q ∈ b.pos, 0 ≤ b.R p q := by
    intro p hp q hq
    by_cases h : p = q
    · subst q
      rw [b.diag]
    · have hh := b.pair_bound p (hpMem p hp) q (hpMem q hq) h
      rw [b.positive_row p hp, b.positive_row q hq] at hh
      linarith
  have hcross : ∀ p ∈ b.pos, (∑ z ∈ b.zero, b.R p z) ≤ 0 := by
    intro p hp
    have hs : 0 ≤ ∑ q ∈ b.pos, b.R p q :=
      Finset.sum_nonneg (fun q hq => hpp p hp q hq)
    have hr := b.positive_row p hp
    unfold Row at hr
    linarith
  have hrows : ∀ i ∈ b.pos ∪ b.zero, Row b.pos b.zero b.R i = 0 := by
    by_cases hZ : b.zero.Nonempty
    · have hpp0 : ∀ p ∈ b.pos, ∀ q ∈ b.pos, b.R p q = 0 := by
        intro p hp q hq
        by_cases h : p = q
        · subst q
          exact b.diag p
        · have hs : (∑ z ∈ b.zero, b.R p q) ≤
              ∑ z ∈ b.zero, (b.size q * b.R z p + b.size p * b.R z q) :=
            Finset.sum_le_sum (fun z hz => b.triangle z hz p hp q hq h)
          have hs1 : (∑ z ∈ b.zero, b.R z p) = ∑ z ∈ b.zero, b.R p z :=
            Finset.sum_congr rfl (fun z _ => b.symm z p)
          have hs2 : (∑ z ∈ b.zero, b.R z q) = ∑ z ∈ b.zero, b.R q z :=
            Finset.sum_congr rfl (fun z _ => b.symm z q)
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum] at hs
          rw [hs1, hs2] at hs
          have hprod : (b.zero.card : ℝ) * b.R p q ≤ 0 :=
            le_trans hs (add_nonpos
              (mul_nonpos_of_nonneg_of_nonpos (b.size_nonneg q hq) (hcross p hp))
              (mul_nonpos_of_nonneg_of_nonpos (b.size_nonneg p hp) (hcross q hq)))
          have hc : 0 < (b.zero.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr hZ
          have hn : b.R p q ≤ 0 := by
            by_contra! hn
            exact (not_lt_of_ge hprod) (mul_pos hc hn)
          exact le_antisymm hn (hpp p hp q hq)
      have hcross0 : ∀ p ∈ b.pos, (∑ z ∈ b.zero, b.R p z) = 0 := by
        intro p hp
        have he := b.positive_row p hp
        unfold Row at he
        have hs : (∑ q ∈ b.pos, b.R p q) = 0 :=
          Finset.sum_eq_zero (fun q hq => hpp0 p hp q hq)
        linarith
      have hswap : (∑ z ∈ b.zero, ∑ p ∈ b.pos, b.R z p) =
          ∑ p ∈ b.pos, ∑ z ∈ b.zero, b.R p z := calc
        _ = ∑ p ∈ b.pos, ∑ z ∈ b.zero, b.R z p := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro p hp
          exact Finset.sum_congr rfl (fun z _ => b.symm z p)
      have hsum : 0 ≤ ∑ z ∈ b.zero, Row b.pos b.zero b.R z := by
        unfold Row
        rw [Finset.sum_add_distrib, hswap]
        have he : (∑ p ∈ b.pos, ∑ z ∈ b.zero, b.R p z) = 0 :=
          Finset.sum_eq_zero (fun p hp => hcross0 p hp)
        rw [he, zero_add]
        exact Finset.sum_nonneg (fun z hz =>
          Finset.sum_nonneg (fun j hj => b.zero_nonneg z hz j hj))
      have heq : (∑ z ∈ b.zero, Row b.pos b.zero b.R z) = 0 :=
        le_antisymm (Finset.sum_nonpos (fun z hz => b.row_nonpos z (hzMem z hz))) hsum
      intro i hi
      rcases Finset.mem_union.mp hi with hp | hz
      · exact b.positive_row i hp
      · have hs : -Row b.pos b.zero b.R i ≤
            ∑ z ∈ b.zero, -Row b.pos b.zero b.R z :=
          Finset.single_le_sum
            (fun z hz => neg_nonneg.mpr (b.row_nonpos z (hzMem z hz))) hz
        rw [Finset.sum_neg_distrib, heq, neg_zero] at hs
        linarith [b.row_nonpos i hi]
    · intro i hi
      rcases Finset.mem_union.mp hi with hp | hz
      · exact b.positive_row i hp
      · exact (hZ ⟨i,hz⟩).elim
  have hentry : ∀ i ∈ b.pos ∪ b.zero, ∀ j ∈ b.pos ∪ b.zero, 0 ≤ b.R i j := by
    intro i hi j hj
    by_cases h : i = j
    · subst j
      rw [b.diag]
    · have hh := b.pair_bound i hi j hj h
      rw [hrows i hi, hrows j hj] at hh
      linarith
  intro i hi j hj
  have hsP : 0 ≤ ∑ p ∈ b.pos, b.R i p :=
    Finset.sum_nonneg (fun p hp => hentry i hi p (hpMem p hp))
  have hsZ : 0 ≤ ∑ z ∈ b.zero, b.R i z :=
    Finset.sum_nonneg (fun z hz => hentry i hi z (hzMem z hz))
  have hr := hrows i hi
  unfold Row at hr
  rcases Finset.mem_union.mp hj with hp | hz
  · have hs : b.R i j ≤ ∑ p ∈ b.pos, b.R i p :=
      Finset.single_le_sum (fun p hp' => hentry i hi p (hpMem p hp')) hp
    exact le_antisymm (by linarith) (hentry i hi j hj)
  · have hs : b.R i j ≤ ∑ z ∈ b.zero, b.R i z :=
      Finset.single_le_sum (fun z hz' => hentry i hi z (hzMem z hz')) hz
    exact le_antisymm (by linarith) (hentry i hi j hj)

theorem one_sided (a b ε : ℝ) (hb : 0 ≤ b) (he : 0 < ε)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ ε → 0 ≤ b*t^2-2*a*t) : a ≤ 0 := by
  by_contra! ha
  let t := min ε (a/(b+1))
  have hden : 0 < b+1 := by linarith
  have ht : 0 < t := lt_min he (div_pos ha hden)
  have hte : t ≤ ε := min_le_left _ _
  have htb : t*(b+1) ≤ a :=
    (le_div_iff₀ hden).mp (min_le_right ε (a/(b+1)))
  have hs : t*b-2*a < 0 := by linarith
  have hn := mul_neg_of_pos_of_neg ht hs
  nlinarith [h t ht.le hte]

theorem orthogonal_min {κ ε : Type*} [Fintype κ] [Fintype ε]
    (d : κ → ℝ) (c : ε → κ → ℝ) (w v : ε → ℝ)
    (h : ∀ e, inner (fun k => d k - predict c w k) (c e) = 0) :
    loss d (predict c w) ≤ loss d (predict c v) := by
  let r : κ → ℝ := fun k => d k - predict c w k
  let δ : κ → ℝ := fun k => predict c v k - predict c w k
  have hδ (k : κ) : δ k = ∑ e, (v e - w e)*c e k := by
    simp only [δ, predict, sub_mul, Finset.sum_sub_distrib]
  have hz : (∑ k, r k * δ k) = 0 := calc
    _ = ∑ k, ∑ e, (v e-w e)*(r k*c e k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hδ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = ∑ e, ∑ k, (v e-w e)*(r k*c e k) := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      rw [← Finset.mul_sum]
      change (v e-w e)*inner r (c e) = 0
      rw [h e, mul_zero]
  have hexp : loss d (predict c v) =
      loss d (predict c w) - 2*(∑ k, r k*δ k) + ∑ k, (δ k)^2 := by
    unfold loss
    rw [← Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [r, δ]
    ring
  have hnn : 0 ≤ ∑ k, (δ k)^2 := Finset.sum_nonneg (fun k _ => sq_nonneg (δ k))
  linarith

theorem refinement_ols {ι κ ε : Type*} [DecidableEq ι] [Fintype κ] [Fintype ε]
    (d : κ → ℝ) (c : ε → κ → ℝ) (w v : ε → ℝ)
    (h : ∀ e, Witness (ι := ι) (inner (fun k => d k - predict c w k) (c e))) :
    loss d (predict c w) ≤ loss d (predict c v) := by
  apply orthogonal_min
  intro e
  rcases h e with hz | ⟨b,A,B,hA,hB,he⟩
  · exact hz
  · rw [he]
    exact Finset.sum_eq_zero (fun i hi =>
      Finset.sum_eq_zero (fun j hj => block_zero b i (hA hi) j (hB hj)))

theorem strict_obstruction {ι : Type*} [DecidableEq ι] (b : Block ι)
    (i j z : ι) (hi : i ∈ b.pos ∪ b.zero) (hj : j ∈ b.pos ∪ b.zero)
    (hz : z ∈ b.pos ∪ b.zero)
    (h : b.R i j < b.size j*b.R z i + b.size i*b.R z j) : False := by
  rw [block_zero b i hi j hj, block_zero b z hz i hi, block_zero b z hz j hj] at h
  simp at h

theorem triple_negative (a b c : ℝ)
    (h : tripleLoss a b c ≤ tripleLoss (-1/2) (3/2) (3/2)) : a = -1/2 := by
  unfold tripleLoss at h
  norm_num at h
  have h1 : (1-a-b)^2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (1-a-c),sq_nonneg (3-b-c)]) (sq_nonneg _)
  have h2 : (1-a-c)^2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (1-a-b),sq_nonneg (3-b-c)]) (sq_nonneg _)
  have h3 : (3-b-c)^2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (1-a-b),sq_nonneg (1-a-c)]) (sq_nonneg _)
  rw [pow_two] at h1 h2 h3
  have e1 := mul_self_eq_zero.mp h1
  have e2 := mul_self_eq_zero.mp h2
  have e3 := mul_self_eq_zero.mp h3
  linarith

theorem quartet_gap (a b c d e f : ℝ) (h : a+b ≤ max (c+d) (e+f)) :
    1/4 ≤ quartetLoss a b c d e f := by
  rcases le_max_iff.mp h with hc | he
  · unfold quartetLoss
    nlinarith [sq_nonneg (2-a-1/4),sq_nonneg (2-b-1/4),
      sq_nonneg (c-3/2-1/4),sq_nonneg (d-3/2-1/4),
      sq_nonneg (3/2-e),sq_nonneg (3/2-f)]
  · unfold quartetLoss
    nlinarith [sq_nonneg (2-a-1/4),sq_nonneg (2-b-1/4),
      sq_nonneg (e-3/2-1/4),sq_nonneg (f-3/2-1/4),
      sq_nonneg (3/2-c),sq_nonneg (3/2-d)]

theorem quartet_attained :
    quartetLoss (7/4) (7/4) (3/2) (3/2) (7/4) (7/4) = 1/4 := by
  norm_num [quartetLoss]

end NonnegativeOLS
