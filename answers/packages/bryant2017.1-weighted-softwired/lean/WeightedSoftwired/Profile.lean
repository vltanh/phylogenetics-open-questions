import WeightedSoftwired.Defs

/-! Complete source-reviewed draft proofs. No Lean compilation is claimed for this package. -/

noncomputable section

namespace WeightedSoftwired

open scoped BigOperators

theorem atom_pos {r w : ℝ} (hr : 0 < r) (hw : 0 < w) (p : ℕ) :
    0 < atom r w p := div_pos hw (pow_pos hr _)

theorem log_atom {r w : ℝ} (hr : 1 < r) (hw : 0 < w) (p : ℕ) :
    Real.log (atom r w p) = -((cost r w p + 1) * Real.log r) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hc := div_mul_cancel₀ (Real.log w) (ne_of_gt (Real.log_pos hr))
  rw [atom, Real.log_div (ne_of_gt hw) (pow_ne_zero _ (ne_of_gt hr0)), Real.log_pow]
  simp only [Nat.cast_add, Nat.cast_one]
  dsimp [cost]
  nlinarith

/-- Exact comparison, including every tie, for arbitrary positive fixed weights. -/
theorem weighted_order {r u v : ℝ} (hr : 1 < r) (hu : 0 < u) (hv : 0 < v)
    (p q : ℕ) :
    atom r u p ≤ atom r v q ↔ cost r v q ≤ cost r u p := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  calc
    atom r u p ≤ atom r v q ↔
        Real.log (atom r u p) ≤ Real.log (atom r v q) :=
      (Real.log_le_log_iff (atom_pos hr0 hu p) (atom_pos hr0 hv q)).symm
    _ ↔ cost r v q ≤ cost r u p := by
      rw [log_atom hr hu p, log_atom hr hv q, neg_le_neg_iff,
        mul_le_mul_iff_of_pos_right (Real.log_pos hr), add_le_add_iff_right]

theorem positive_support {α : Type*} (S : Finset α) (w : α → ℝ)
    (hn : ∀ a ∈ S, 0 ≤ w a) (hs : 0 < ∑ a ∈ S, w a) :
    (support S w).Nonempty := by
  classical
  by_contra h
  have hz : ∀ a ∈ S, w a = 0 := by
    intro a ha
    have hnpos : ¬0 < w a := by
      intro hp
      exact h ⟨a, by simp [support, ha, hp]⟩
    exact le_antisymm (le_of_not_gt hnpos) (hn a ha)
  have hsum : (∑ a ∈ S, w a) = 0 := Finset.sum_eq_zero hz
  linarith

/-- Zero-weight trees are excluded, rather than assigned the total-function value log(0). -/
theorem weighted_best_iff {α : Type*} (S : Finset α) (w : α → ℝ) (p : α → ℕ)
    {r : ℝ} (hr : 1 < r) (hn : ∀ a ∈ S, 0 ≤ w a)
    (hs : 0 < ∑ a ∈ S, w a) (a : α) :
    Best S (fun b => atom r (w b) (p b)) a ↔
      LeastCost (support S w) (fun b => cost r (w b) (p b)) a := by
  classical
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  constructor
  · rintro ⟨ha, hbest⟩
    obtain ⟨b, hb⟩ := positive_support S w hn hs
    have hb' : b ∈ S ∧ 0 < w b := by simpa [support] using hb
    have hwa : 0 < w a := by
      by_contra h
      have hzero : w a = 0 := le_antisymm (le_of_not_gt h) (hn a ha)
      have hp := atom_pos hr0 hb'.2 (p b)
      have hle := hbest b hb'.1
      simp only [atom, hzero, zero_div] at hle
      exact (not_lt_of_ge hle) hp
    refine ⟨by simp [support, ha, hwa], ?_⟩
    intro b hb
    have hb' : b ∈ S ∧ 0 < w b := by simpa [support] using hb
    exact (weighted_order hr hb'.2 hwa (p b) (p a)).mp (hbest b hb'.1)
  · rintro ⟨ha, hleast⟩
    have ha' : a ∈ S ∧ 0 < w a := by simpa [support] using ha
    refine ⟨ha'.1, ?_⟩
    intro b hb
    by_cases hp : 0 < w b
    · exact (weighted_order hr hp ha'.2 (p b) (p a)).mpr
        (hleast b (by simp [support, hb, hp]))
    · have hz : w b = 0 := le_antisymm (le_of_not_gt hp) (hn b hb)
      simpa only [atom, hz, zero_div] using (atom_pos hr0 ha'.2 (p a)).le

theorem weighted_best_exists {α : Type*} (S : Finset α) (w : α → ℝ) (p : α → ℕ)
    {r : ℝ} (hr : 1 < r) (hn : ∀ a ∈ S, 0 ≤ w a)
    (hs : 0 < ∑ a ∈ S, w a) :
    ∃ a, Best S (fun b => atom r (w b) (p b)) a ∧
      LeastCost (support S w) (fun b => cost r (w b) (p b)) a := by
  classical
  obtain ⟨b, hb⟩ := positive_support S w hn hs
  have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
  obtain ⟨a, ha, hamax⟩ := S.exists_max_image (fun b => atom r (w b) (p b)) ⟨b, hbS⟩
  have hbest : Best S (fun b => atom r (w b) (p b)) a := ⟨ha, hamax⟩
  exact ⟨a, hbest, (weighted_best_iff S w p hr hn hs a).mp hbest⟩

/-- A separate classical tree-profile theorem can be supplied as upper bounds and attainments.
Here Θ may be the entire network substitution-parameter space; no joint optimizer across trees
is required, since the source criterion takes a maximum, not a sum, over the trees. -/
theorem profile_transfer {α Θ : Type*} (S : Finset α) (w : α → ℝ) (p : α → ℕ)
    (L : α → Θ → ℝ) (r : ℝ) (hn : ∀ a ∈ S, 0 ≤ w a)
    (upper : ∀ a ∈ S, ∀ θ, L a θ ≤ 1 / r ^ (p a + 1))
    (attains : ∀ a ∈ S, ∃ θ, L a θ = 1 / r ^ (p a + 1))
    (a : α) (hbest : Best S (fun b => atom r (w b) (p b)) a) :
    (∀ b ∈ S, ∀ θ, w b * L b θ ≤ atom r (w a) (p a)) ∧
      ∃ θ, w a * L a θ = atom r (w a) (p a) := by
  constructor
  · intro b hb θ
    calc
      w b * L b θ ≤ w b * (1 / r ^ (p b + 1)) :=
        mul_le_mul_of_nonneg_left (upper b hb θ) (hn b hb)
      _ = atom r (w b) (p b) := by simp [atom, div_eq_mul_inv]
      _ ≤ atom r (w a) (p a) := hbest.2 b hb
  · obtain ⟨θ, hθ⟩ := attains a hbest.1
    exact ⟨θ, by simp [hθ, atom, div_eq_mul_inv]⟩

theorem log_sequence {ι : Type*} (I : Finset ι) {r : ℝ} (hr : 1 < r)
    (w : ι → ℝ) (p : ι → ℕ) (hw : ∀ i ∈ I, 0 < w i) :
    Real.log (sequenceLikelihood I r w p) =
      -((sequenceCost I r w p + (I.card : ℝ)) * Real.log r) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  unfold sequenceLikelihood sequenceCost
  calc
    Real.log (∏ i ∈ I, atom r (w i) (p i)) =
        ∑ i ∈ I, Real.log (atom r (w i) (p i)) :=
      Real.log_prod fun i hi => ne_of_gt (atom_pos hr0 (hw i hi) (p i))
    _ = ∑ i ∈ I, -((cost r (w i) (p i) + 1) * Real.log r) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact log_atom hr (hw i hi) (p i)
    _ = -(((∑ i ∈ I, cost r (w i) (p i)) + (I.card : ℝ)) * Real.log r) := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
      simp

theorem sequence_identity {ι : Type*} (I : Finset ι) {r : ℝ} (hr : 1 < r)
    (w : ι → ℝ) (p : ι → ℕ) (hw : ∀ i ∈ I, 0 < w i) :
    sequenceLikelihood I r w p =
      Real.exp (-((sequenceCost I r w p + (I.card : ℝ)) * Real.log r)) := by
  have hp : 0 < sequenceLikelihood I r w p := by
    exact Finset.prod_pos fun i hi => atom_pos (lt_trans zero_lt_one hr) (hw i hi) (p i)
  calc
    sequenceLikelihood I r w p = Real.exp (Real.log (sequenceLikelihood I r w p)) :=
      (Real.exp_log hp).symm
    _ = _ := congrArg Real.exp (log_sequence I hr w p hw)

/-- The product of sitewise maxima is the global maximum over independent sitewise choices.
This is the precise no-common-mechanism selection statement used with sequence_identity. -/
theorem sequence_selection_optimal {ι α : Type*} (I : Finset ι) (S : ι → Finset α)
    {r : ℝ} (hr : 0 < r) (w : ι → α → ℝ) (p : ι → α → ℕ)
    (a b : ι → α) (hn : ∀ i ∈ I, ∀ t ∈ S i, 0 ≤ w i t)
    (ha : ∀ i ∈ I, Best (S i) (fun t => atom r (w i t) (p i t)) (a i))
    (hb : ∀ i ∈ I, b i ∈ S i) :
    sequenceLikelihood I r (fun i => w i (b i)) (fun i => p i (b i)) ≤
      sequenceLikelihood I r (fun i => w i (a i)) (fun i => p i (a i)) := by
  apply Finset.prod_le_prod₀
  · intro i hi
    exact div_nonneg (hn i hi (b i) (hb i hi)) (le_of_lt (pow_pos hr _))
  · intro i hi
    exact (ha i hi).2 (b i) (hb i hi)

theorem sequence_order {ι : Type*} (I : Finset ι) {r : ℝ} (hr : 1 < r)
    (w v : ι → ℝ) (p q : ι → ℕ)
    (hw : ∀ i ∈ I, 0 < w i) (hv : ∀ i ∈ I, 0 < v i) :
    sequenceLikelihood I r w p ≤ sequenceLikelihood I r v q ↔
      sequenceCost I r v q ≤ sequenceCost I r w p := by
  have hwp : 0 < sequenceLikelihood I r w p :=
    Finset.prod_pos fun i hi => atom_pos (lt_trans zero_lt_one hr) (hw i hi) (p i)
  have hvp : 0 < sequenceLikelihood I r v q :=
    Finset.prod_pos fun i hi => atom_pos (lt_trans zero_lt_one hr) (hv i hi) (q i)
  calc
    sequenceLikelihood I r w p ≤ sequenceLikelihood I r v q ↔
        Real.log (sequenceLikelihood I r w p) ≤ Real.log (sequenceLikelihood I r v q) :=
      (Real.log_le_log_iff hwp hvp).symm
    _ ↔ sequenceCost I r v q ≤ sequenceCost I r w p := by
      rw [log_sequence I hr w p hw, log_sequence I hr v q hv,
        neg_le_neg_iff, mul_le_mul_iff_of_pos_right (Real.log_pos hr), add_le_add_iff_right]

/-- The conclusion means that a weight-dependent multiplier of the *unshifted* mutation count
cannot preserve every component ranking. Both zero-count costs tie, but their weighted
likelihoods differ. This does not rule out additive penalties or data-dependent multipliers. -/
theorem no_multiplicative_scaling {r u v : ℝ} (hr : 0 < r) (hu : 0 < u)
    (huv : u < v) :
    ¬∃ a b : ℝ, ∀ p q : ℕ,
      a * (p : ℝ) ≤ b * (q : ℝ) ↔ atom r v q ≤ atom r u p := by
  rintro ⟨a, b, h⟩
  have hzero : atom r v 0 ≤ atom r u 0 := (h 0 0).mp (by simp)
  have hstrict : atom r u 0 < atom r v 0 := by
    simpa only [atom, zero_add, pow_one] using (div_lt_div_iff_of_pos_right hr).mpr huv
  exact (not_lt_of_ge hzero) hstrict

theorem uniform_cost (r q : ℝ) (p : ℕ) :
    cost r (1 / q) p = (p : ℝ) + Real.log q / Real.log r := by
  simp [cost, one_div, Real.log_inv, neg_div, sub_neg_eq_add]

theorem uniform_sequence_cost {ι : Type*} (I : Finset ι) (r q : ℝ) (p : ι → ℕ) :
    sequenceCost I r (fun _ => 1 / q) p =
      (∑ i ∈ I, (p i : ℝ)) + (I.card : ℝ) * (Real.log q / Real.log r) := by
  unfold sequenceCost
  simp_rw [uniform_cost]
  rw [Finset.sum_add_distrib]
  simp

/-- Allowing a separate unrestricted probability vector at each site removes the weighting
penalty. This statement concerns the full simplex, including point masses, and does not claim
that an arbitrary inheritance-parameter model can realize every vector in that simplex. -/
theorem free_weights_collapse {α : Type*} (S : Finset α) (p : α → ℕ)
    {r : ℝ} (hr : 0 < r) (a : α)
    (ha : Best S (fun b => atom r 1 (p b)) a) :
    (∀ w : α → ℝ, NormalizedWeights S w →
      ∀ b ∈ S, atom r (w b) (p b) ≤ atom r 1 (p a)) ∧
    NormalizedWeights S (pointWeight a) ∧
      atom r (pointWeight a a) (p a) = atom r 1 (p a) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro w hw b hb
    have hwb : w b ≤ 1 := by
      rw [← hw.2]
      exact Finset.single_le_sum hw.1 hb
    calc
      atom r (w b) (p b) ≤ atom r 1 (p b) :=
        div_le_div_of_nonneg_right hwb (le_of_lt (pow_pos hr _))
      _ ≤ atom r 1 (p a) := ha.2 b hb
  · constructor
    · intro b _hb
      simp only [pointWeight]
      split_ifs <;> norm_num
    · simp [pointWeight, ha.1]
  · simp [pointWeight]

end WeightedSoftwired
