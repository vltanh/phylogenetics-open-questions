module

public import WeightedSoftwired.TreeDefs
public import WeightedSoftwired.Profile

@[expose] public section

namespace WeightedSoftwired

variable {ι B : Type*}

theorem ratios_bound (I : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ I, 0 ≤ f i) (h : ∑ i ∈ I, f i ≤ (I.card : ℝ)) :
    (∏ i ∈ I, f i) ≤ 1 ∧ ((∏ i ∈ I, f i) = 1 → ∀ i ∈ I, f i = 1) := by
  by_cases hp : ∀ i ∈ I, 0 < f i
  · have hlog := Real.log_prod (f := f) (s := I) (fun i hi => (hp i hi).ne')
    have bound (i : ι) (hi : i ∈ I) := Real.log_le_sub_one_of_pos (hp i hi)
    have hsum : (∑ i ∈ I, (f i-1)) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      simpa using sub_nonpos.mpr h
    constructor
    · rw [← Real.log_nonpos_iff (Finset.prod_nonneg h0), hlog]
      exact (Finset.sum_le_sum bound).trans hsum
    · intro he i hi
      by_contra hn
      have hh := Finset.sum_lt_sum bound ⟨i,hi,Real.log_lt_sub_one_of_pos (hp i hi) hn⟩
      rw [← hlog,he,Real.log_one] at hh
      exact not_lt_of_ge hsum hh
  · push Not at hp
    obtain ⟨i,hi,hn⟩ := hp
    simp [Finset.prod_eq_zero hi (le_antisymm hn (h0 i hi))]

variable [DecidableEq B]

theorem count_group (I : Finset ι) (S : Finset B) (a : ι → B)
    (ha : ∀ i ∈ I, a i ∈ S) (v : B → ℝ) :
    (∑ i ∈ I, v (a i)) = ∑ b ∈ S, ((fibre I a b).card : ℝ) * v b := by
  rw [← Finset.sum_fiberwise_of_maps_to ha (fun i => v (a i))]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ∑ _i ∈ fibre I a b, v b := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := by simp

theorem empirical_normalized (I : Finset ι) (S : Finset B) (a : ι → B)
    (hi : I.Nonempty) (ha : ∀ i ∈ I, a i ∈ S) :
    NormalizedWeights S (frequencies I a) ∧ ∀ i ∈ I, 0 < frequencies I a (a i) := by
  have hI : 0 < (I.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hi
  have hc : (∑ b ∈ S, ((fibre I a b).card : ℝ)) = I.card := by
    simpa using (count_group I S a ha (fun _ => 1)).symm
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro b _
    unfold frequencies
    positivity
  · simp only [frequencies, ← Finset.sum_div,hc,div_self hI.ne']
  · intro i h
    have hcount : 0 < (fibre I a (a i)).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨h,rfl⟩⟩
    unfold frequencies
    positivity

theorem empirical_ratio (I : Finset ι) (S : Finset B) (a : ι → B)
    (ha : ∀ i ∈ I, a i ∈ S) (w : B → ℝ) (hw : NormalizedWeights S w) :
    (∑ i ∈ I, w (a i) / frequencies I a (a i)) ≤ (I.card:ℝ) := by
  rw [count_group I S a ha (fun b => w b / frequencies I a b)]
  calc
    _ ≤ ∑ b ∈ S, (I.card:ℝ) * w b := by
      apply Finset.sum_le_sum
      intro b hb
      by_cases h : (fibre I a b).card = 0
      · simp only [h,Nat.cast_zero,zero_mul]
        exact mul_nonneg (by positivity) (hw.1 b hb)
      · have hc : ((fibre I a b).card:ℝ) ≠ 0 := by exact_mod_cast h
        unfold frequencies
        rw [div_div_eq_mul_div]
        apply le_of_eq
        field_simp
    _ = _ := by rw [← Finset.mul_sum,hw.2,mul_one]

theorem shared_fit (I : Finset ι) (S : Finset B) (a : ι → B)
    (hi : I.Nonempty) (ha : ∀ i ∈ I, a i ∈ S) {r : ℝ} (hr : 1 < r)
    (p : ι → ℕ) (w : B → ℝ) (hw : NormalizedWeights S w) :
    sequenceLikelihood I r (fun i => w (a i)) p ≤
      sequenceLikelihood I r (fun i => frequencies I a (a i)) p ∧
    (sequenceLikelihood I r (fun i => w (a i)) p =
      sequenceLikelihood I r (fun i => frequencies I a (a i)) p ↔
      ∀ b ∈ S, w b = frequencies I a b) := by
  have he := empirical_normalized I S a hi ha
  let f (i : ι) := w (a i) / frequencies I a (a i)
  have hf (i : ι) (h : i ∈ I) : 0 ≤ f i := div_nonneg (hw.1 _ (ha i h)) (he.2 i h).le
  have hratio := ratios_bound I f hf (empirical_ratio I S a ha w hw)
  have hl : 0 < sequenceLikelihood I r (fun i => frequencies I a (a i)) p :=
    Finset.prod_pos fun i h => atom_pos (zero_lt_one.trans hr) (he.2 i h) _
  have eq : sequenceLikelihood I r (fun i => w (a i)) p =
      (∏ i ∈ I, f i) * sequenceLikelihood I r (fun i => frequencies I a (a i)) p := by
    unfold sequenceLikelihood
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i h
    have hne := (he.2 i h).ne'
    unfold f atom
    field_simp
  constructor
  · rw [eq]
    exact mul_le_of_le_one_left hl.le hratio.1
  · constructor
    · intro h
      rw [eq] at h
      have hprod := (mul_right_cancel₀ hl.ne' (h.trans (one_mul _).symm))
      have hit (i : ι) (hi' : i ∈ I) : w (a i) = frequencies I a (a i) :=
        (div_eq_one_iff_eq (he.2 i hi').ne').mp (hratio.2 hprod i hi')
      have hle (b : B) (hb : b ∈ S) : frequencies I a b ≤ w b := by
        by_cases hex : ∃ i ∈ I, a i = b
        · obtain ⟨i,hx,rfl⟩ := hex
          exact (hit i hx).ge
        · have h0 : fibre I a b = ∅ := by
            ext i
            simp [fibre]
            exact fun hx hax => hex ⟨i,hx,hax⟩
          simpa [frequencies,h0] using hw.1 b hb
      have hall := (Finset.sum_eq_sum_iff_of_le hle).mp (he.1.2.trans hw.2.symm)
      exact fun b hb => (hall b hb).symm
    · intro h
      exact Finset.prod_congr rfl fun i hi' => by simp only [h _ (ha i hi')]

theorem shared_penalty (I : Finset ι) (S : Finset B) (a : ι → B)
    (ha : ∀ i ∈ I, a i ∈ S) (r : ℝ) (p : ι → ℕ) :
    sharedCost I r a p =
      (∑ i ∈ I, (p i : ℝ)) -
      ∑ b ∈ S, (fibre I a b).card * (Real.log (frequencies I a b) / Real.log r) := by
  unfold sharedCost sequenceCost cost
  rw [Finset.sum_sub_distrib, count_group I S a ha
    (fun b => Real.log (frequencies I a b) / Real.log r)]


theorem joint_best (I : Finset ι) (S : Finset B) (hi : I.Nonempty)
    {r : ℝ} (hr : 1 < r) (p : ι → B → ℕ)
    (a : ι → B) (ha : ∀ i ∈ I, a i ∈ S) (w : B → ℝ) (hw : NormalizedWeights S w) :
    (∀ b : ι → B, (∀ i ∈ I, b i ∈ S) → ∀ v, NormalizedWeights S v →
       sequenceLikelihood I r (fun i => v (b i)) (fun i => p i (b i)) ≤
         sequenceLikelihood I r (fun i => w (a i)) (fun i => p i (a i))) ↔
    (∀ t ∈ S, w t = frequencies I a t) ∧
      ∀ b : ι → B, (∀ i ∈ I, b i ∈ S) →
        sharedCost I r a (fun i => p i (a i)) ≤ sharedCost I r b (fun i => p i (b i)) := by
  have hfit := shared_fit I S a hi ha hr (fun i => p i (a i)) w hw
  have hna := empirical_normalized I S a hi ha
  constructor
  · intro h
    have eq := le_antisymm hfit.1 (h a ha _ hna.1)
    refine ⟨hfit.2.mp eq,?_⟩
    intro b hb
    have hnb := empirical_normalized I S b hi hb
    exact (sequence_order I hr _ _ _ _ hnb.2 hna.2).mp
      ((h b hb _ hnb.1).trans_eq eq)
  · rintro ⟨hw',hc⟩ b hb v hv
    have hnb := empirical_normalized I S b hi hb
    rw [hfit.2.mpr hw']
    exact (shared_fit I S b hi hb hr _ v hv).1.trans
      ((sequence_order I hr _ _ _ _ hnb.2 hna.2).mpr (hc b hb))


theorem tally_step [DecidableEq ι] (I : Finset ι) (i : ι) (hi : i ∉ I)
    (a : ι → B) (t : B) :
    (fibre (insert i I) a t).card =
      (fibre I a t).card + if a i = t then 1 else 0 := by
  have hn : i ∉ fibre I a t := by simp [fibre,hi]
  rw [fibre, Finset.filter_insert]
  by_cases h : a i = t
  · exact (by simp only [h,ite_true];exact Finset.card_insert_of_notMem hn)
  · simp [h,fibre]

theorem tally_order (I : Finset ι) (S : Finset B) (a b : ι → B)
    (ha : ∀ i ∈ I, a i ∈ S) (hb : ∀ i ∈ I, b i ∈ S)
    (h : ∀ t ∈ S, (fibre I a t).card = (fibre I b t).card)
    (r : ℝ) (p q : ι → ℕ) :
    sharedCost I r a p ≤ sharedCost I r b q ↔
      (∑ i ∈ I, p i) ≤ ∑ i ∈ I, q i := by
  rw [shared_penalty I S a ha,shared_penalty I S b hb]
  have he : (∑ t ∈ S, (fibre I a t).card * (Real.log (frequencies I a t) / Real.log r)) =
      ∑ t ∈ S, (fibre I b t).card * (Real.log (frequencies I b t) / Real.log r) :=
    Finset.sum_congr rfl fun t ht => by simp only [frequencies,h t ht]
  rw [he,sub_le_sub_iff_right]
  exact_mod_cast Iff.rfl

end WeightedSoftwired
