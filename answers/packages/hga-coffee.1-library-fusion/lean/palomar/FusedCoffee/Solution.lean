module

public import FusedCoffee.Defs

public section

namespace FusedCoffee

open scoped BigOperators

theorem normalization_mass_split {α : Type*} [DecidableEq α] (A B : List (Atom α))
    (atom : Atom α) (a b : ℚ) (split : a + b = atom.mass) (p : α) :
    Marginal (A ++ [atom] ++ B) p =
      Marginal (A ++ [⟨a, atom.pairs⟩, ⟨b, atom.pairs⟩] ++ B) p := by
  by_cases hp : p ∈ atom.pairs <;>
    simp [Marginal, Mass, hp, ← split, add_assoc]

theorem competing_support {α : Type*} [DecidableEq α] (A : List (Atom α))
    (mass : 0 < Mass A) (nonnegative : ∀ a ∈ A, 0 ≤ a.mass)
    (p q : α) (exclusion : ∀ a ∈ A, ¬(p ∈ a.pairs ∧ q ∈ a.pairs)) :
    Marginal A p + Marginal A q ≤ 1 := by
  simp only [Marginal, ← add_div]
  apply (div_le_iff₀ mass).2
  rw [one_mul]
  clear mass
  induction A with
  | nil => simp [Mass]
  | cons head tail ih =>
    have hnon := nonnegative head (by simp)
    have hexc := exclusion head (by simp)
    have htail := ih (fun x hx => nonnegative x (by simp [hx]))
      (fun x hx => exclusion x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, Mass] at htail ⊢
    by_cases hp : p ∈ head.pairs <;> by_cases hq : q ∈ head.pairs
    · exact False.elim (hexc ⟨hp, hq⟩)
    · simp only [hp, hq, ite_true, ite_false]
      linarith
    · simp only [hp, hq, ite_true, ite_false]
      linarith
    · simp only [hp, hq, ite_false]
      linarith

private theorem support_merge {n : ℕ} (w : PairWeight n) (p : Library n)
    (a b : Column n) (h : DisjointColumns a b) :
    Support w p (mergeColumn a b) = Support w p a + Support w p b + CrossSupport w p a b := by
  simp only [Support, CrossSupport, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rcases h i with hi | hi <;> rcases h j with hj | hj <;>
    by_cases ha : a i = 0 <;> by_cases hb : a j = 0 <;>
    simp_all [mergeColumn, Cross]

private theorem length_merge {n : ℕ} (w : PairWeight n) (a b : Column n)
    (h : DisjointColumns a b) :
    Length w (mergeColumn a b) = Length w a + Length w b - Saving w a b := by
  simp only [Length, Saving, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rcases h i with hi | hi <;> rcases h j with hj | hj <;>
    by_cases ha : a i = 0 <;> by_cases hb : a j = 0 <;>
    simp_all [mergeColumn, Cross]

theorem merge_score {n : ℕ} (w : PairWeight n) (p q : Library n)
    (a b : Column n) (h : DisjointColumns a b) :
    ColumnScore w p q (mergeColumn a b) =
      ((ColumnScore w p q a).add (ColumnScore w p q b)).save (MatchGain w p q a b) := by
  apply Triple.ext
  · exact support_merge w p a b h
  · exact support_merge w q a b h
  · exact length_merge w a b h

private theorem total_append {α : Type*} (f : α → Triple) (xs ys : List α) :
    Total f (xs ++ ys) = (Total f xs).add (Total f ys) := by
  induction xs with
  | nil => ext <;> simp [Total, Triple.add]
  | cons x xs ih =>
    simp only [List.cons_append, Total, ih]
    ext <;> simp [Triple.add, add_assoc]

theorem window_components {n : ℕ} (w : PairWeight n) (p q : Library n)
    (unchanged : List (Column n)) (matched : List (Column n × Column n))
    (disj : ∀ xy ∈ matched, DisjointColumns xy.1 xy.2) :
    Total (ColumnScore w p q) (unchanged ++ matched.map (fun s => mergeColumn s.1 s.2)) =
      (Total (ColumnScore w p q) (unchanged ++ matched.flatMap (fun s => [s.1, s.2]))).save
        (Total (fun s : Column n × Column n => MatchGain w p q s.1 s.2) matched) := by
  rw [total_append, total_append]
  induction matched with
  | nil => ext <;> simp [Total, Triple.add, Triple.save]
  | cons head tail ih =>
    have merged := merge_score w p q _ _ (disj head (by simp))
    have tailEq := ih (fun x hx => disj x (by simp [hx]))
    simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append, Total]
    rw [merged]
    ext <;>
      simp only [Triple.add, Triple.save] at tailEq ⊢
    · have h := congrArg Triple.g tailEq
      dsimp [Triple.add, Triple.save] at h
      linarith
    · have h := congrArg Triple.l tailEq
      dsimp [Triple.add, Triple.save] at h
      linarith
    · have h := congrArg Triple.d tailEq
      dsimp [Triple.add, Triple.save] at h
      linarith

theorem parametric_slack (base delta : Triple) (θ r : ℚ)
    (positive : 0 < base.d - delta.d) :
    r ≤ (base.save delta).ratio θ ↔ 0 ≤ Slack θ r base delta := by
  simp only [Triple.ratio, Triple.save]
  rw [le_div_iff₀ positive]
  unfold Slack Triple.mix
  constructor <;> intro h <;> linarith only [h]

theorem rational_separation (a b d e B : ℕ)
    (hd : 0 < d) (he : 0 < e) (dB : d ≤ B) (eB : e ≤ B)
    (lt : (a : ℚ) / d < (b : ℚ) / e) :
    1 / ((B : ℚ) ^ 2) ≤ (b : ℚ) / e - (a : ℚ) / d := by
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  have heq : 0 < (e : ℚ) := by exact_mod_cast he
  have hdB : (d : ℚ) ≤ B := by exact_mod_cast dB
  have heB : (e : ℚ) ≤ B := by exact_mod_cast eB
  have hB : 0 < (B : ℚ) := hdq.trans_le hdB
  have strict : (a : ℚ) * e < (b : ℚ) * d := (div_lt_div_iff₀ hdq heq).mp lt
  have natStrict : a * e < b * d := by exact_mod_cast strict
  have unit : (a : ℚ) * e + 1 ≤ (b : ℚ) * d := by
    exact_mod_cast (show a * e + 1 ≤ b * d by omega)
  have diff : (b : ℚ) / e - (a : ℚ) / d =
      ((b : ℚ) * d - (a : ℚ) * e) / ((d : ℚ) * e) := by
    field_simp
  have bound : (d : ℚ) * e ≤ (B : ℚ) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hdB heB heq.le hB.le
  rw [diff]
  calc
    1 / (B : ℚ) ^ 2 ≤ 1 / ((d : ℚ) * e) := one_div_le_one_div_of_le (by positivity) bound
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem affine_interpolate (x : Triple) (l θ r : ℚ)
    (dist : l < r) :
    x.ratio θ = (1 - (θ - l) / (r - l)) * x.ratio l + (θ - l) / (r - l) * x.ratio r := by
  have hd : r - l ≠ 0 := sub_ne_zero.mpr dist.ne'
  unfold Triple.ratio Triple.mix
  by_cases hx : x.d = 0
  · simp [hx]
  · field_simp
    ring

theorem interval_certificate (x y : Triple) (l r : ℚ) (hle : l ≤ r) :
    ((∀ θ, l ≤ θ → θ ≤ r → y.ratio θ ≤ x.ratio θ) ↔
      (y.ratio l ≤ x.ratio l ∧ y.ratio r ≤ x.ratio r)) ∧
    (∀ θ, l ≤ θ → θ ≤ r → min (x.ratio l) (x.ratio r) ≤ x.ratio θ) := by
  rcases hle.eq_or_lt with h | dist
  · subst r
    constructor
    · constructor
      · intro h
        exact ⟨h l le_rfl le_rfl, h l le_rfl le_rfl⟩
      · intro h θ hl hr
        simpa [le_antisymm hr hl] using h.1
    · intro θ hl hr
      simp [le_antisymm hr hl]
  · have mix_nonnegative (θ : ℚ) (hl : l ≤ θ) : 0 ≤ (θ - l) / (r - l) :=
      div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr dist.le)
    have rest_nonnegative (θ : ℚ) (hr : θ ≤ r) : 0 ≤ 1 - (θ - l) / (r - l) := by
      apply sub_nonneg.mpr
      rw [div_le_iff₀ (sub_pos.mpr dist)]
      linarith
    constructor
    · constructor
      · intro h
        exact ⟨h l le_rfl dist.le, h r dist.le le_rfl⟩
      · intro h θ hl hr
        rw [affine_interpolate x l θ r dist, affine_interpolate y l θ r dist]
        exact add_le_add (mul_le_mul_of_nonneg_left h.1 (rest_nonnegative θ hr))
          (mul_le_mul_of_nonneg_left h.2 (mix_nonnegative θ hl))
    · intro θ hl hr
      rw [affine_interpolate x l θ r dist]
      have a := mul_le_mul_of_nonneg_left (min_le_left (x.ratio l) (x.ratio r))
        (rest_nonnegative θ hr)
      have b := mul_le_mul_of_nonneg_left (min_le_right (x.ratio l) (x.ratio r))
        (mix_nonnegative θ hl)
      linarith only [a, b]

theorem pareto_completion (base x y z : Triple) (θ : ℚ)
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (dom : x.dominates y)
    (gp : 0 ≤ (base.save (y.add z)).mix θ) (pos : 0 < base.d - x.d - z.d) :
    (base.save (y.add z)).ratio θ ≤ (base.save (x.add z)).ratio θ := by
  rcases dom with ⟨hg, hl, hd⟩
  have good : 0 < base.d - (x.d + z.d) := by linarith
  have loose : base.d - (x.d + z.d) ≤ base.d - (y.d + z.d) := by linarith
  have g := mul_le_mul_of_nonneg_left hg (show 0 ≤ 1 - θ by linarith)
  have l := mul_le_mul_of_nonneg_left hl lo
  simp only [Triple.ratio, Triple.save, Triple.add]
  have smaller := div_le_div_of_nonneg_left gp good loose
  simp only [Triple.save, Triple.add] at smaller
  exact smaller.trans (div_le_div_of_nonneg_right (by simp [Triple.mix]; linarith) good.le)

private theorem slot_strict {i j : ℕ} (hi : 0 < i) (hij : i < j) (left right : Bool) :
    (Slot i left).2 < (Slot j right).2 := by
  cases left <;> cases right <;> simp [Slot] <;> omega

private theorem slot_injective (i : ℕ) :
    Function.Injective (Slot i) := by
  intro a b h
  have hsnd := congrArg Prod.snd h
  cases a <;> cases b <;> simp_all [Slot]

private theorem chain_card {n m : ℕ} {C : Finset Cell} (inc : Increasing C)
    (grid : InGrid n m C) : C.card ≤ n := by
  have injective : Set.InjOn Prod.fst (↑C : Set Cell) := by
    intro x hx y hy equal
    by_contra ne
    rcases inc x hx y hy ne with h | h <;> omega
  rw [← Finset.card_image_of_injOn injective]
  have subset : C.image Prod.fst ⊆ Finset.Icc 1 n := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hlo, hhi, _, _⟩ := grid p hp
    exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  exact (Finset.card_le_card subset).trans (by simp)

private theorem selected_disjoint (n : ℕ) {C : Finset Cell} (inc : Increasing C) :
    Disjoint (Selected n C false) (Selected n C true) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  have hne : Slot i false ≠ Slot i true := by
    intro he
    exact Bool.false_ne_true (slot_injective i he)
  rcases inc _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2 hne with h | h
  · exact (lt_irrefl i) h.1
  · exact (lt_irrefl i) h.1

/-- The normalized two-row threshold problem contains the integer partition problem. -/
theorem partition_equivalence (n Cmax : ℕ) (weights : ℕ → ℕ) (nn : 0 < n)
    (bounds : ∀ i ∈ Finset.Icc 1 n, 0 < weights i ∧ weights i ≤ Cmax) :
    let T := ∑ i ∈ Finset.Icc 1 n, weights i
    let threshold := (T : ℚ) / (4 * (n : ℚ) * Cmax)
    (∃ C, Increasing C ∧ InGrid n (2 * n) C ∧
      threshold ≤ min (PartitionScore n Cmax weights C false) (PartitionScore n Cmax weights C true)) ↔
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ 2 * (∑ i ∈ S, weights i) = T := by
  let U := Finset.Icc 1 n
  let T := ∑ i ∈ U, weights i
  let full : ℚ := 2 * (n : ℚ) * Cmax
  let threshold : ℚ := (T : ℚ) / (4 * (n : ℚ) * Cmax)
  change (∃ C, Increasing C ∧ InGrid n (2 * n) C ∧
    threshold ≤ min (PartitionScore n Cmax weights C false) (PartitionScore n Cmax weights C true)) ↔
    ∃ S : Finset ℕ, S ⊆ U ∧ 2 * (∑ i ∈ S, weights i) = T
  have npos : 0 < (n : ℚ) := by exact_mod_cast nn
  have cpos : 0 < (Cmax : ℚ) := by
    have w := bounds 1 (Finset.mem_Icc.mpr ⟨le_rfl, nn⟩)
    exact_mod_cast w.1.trans_le w.2
  have fpos : 0 < full := by dsimp [full]; positivity
  have thresh : threshold = ((T : ℚ) / 2) / full := by
    dsimp [threshold, full]
    field_simp
    norm_num
  constructor
  · rintro ⟨C, inc, grid, score⟩
    have cardNat := chain_card inc grid
    have cardQ : (C.card : ℚ) ≤ n := by exact_mod_cast cardNat
    have denominator : full ≤ (Cmax : ℚ) * (3 * (n : ℚ) - C.card) := by
      unfold full
      have h := mul_le_mul_of_nonneg_left
        (show 2 * (n : ℚ) ≤ 3 * n - C.card by linarith) cpos.le
      linarith only [h]
    have score_lower (side : Bool) (hs : threshold ≤ PartitionScore n Cmax weights C side) :
        T ≤ 2 * (∑ i ∈ Selected n C side, weights i) := by
      have h := hs.trans (div_le_div_of_nonneg_left
        (a := ∑ i ∈ Selected n C side, (weights i : ℚ)) (by positivity) fpos denominator)
      rw [thresh] at h
      have halfBound := (div_le_div_iff_of_pos_right fpos).mp h
      have hsum : (∑ i ∈ Selected n C side, (weights i : ℚ)) =
          ((∑ i ∈ Selected n C side, weights i : ℕ) : ℚ) := by simp
      rw [hsum] at halfBound
      exact_mod_cast (show (T : ℚ) ≤ 2 * ((∑ i ∈ Selected n C side, weights i : ℕ) : ℚ) by
        linarith)
    have hl := score_lower false (score.trans (min_le_left _ _))
    have hr := score_lower true (score.trans (min_le_right _ _))
    have hu : Selected n C false ∪ Selected n C true ⊆ U := by
      intro i hi
      rcases Finset.mem_union.mp hi with h | h <;> exact (Finset.mem_filter.mp h).1
    have hsum : (∑ i ∈ Selected n C false, weights i) +
        (∑ i ∈ Selected n C true, weights i) ≤ T := by
      rw [← Finset.sum_union (selected_disjoint n inc)]
      exact Finset.sum_le_sum_of_subset hu
    exact ⟨Selected n C false, Finset.filter_subset _ _, by omega⟩
  · rintro ⟨S, subset, balance⟩
    classical
    let f : ℕ → Cell := fun i => Slot i (decide (i ∉ S))
    let C := U.image f
    have first (i : ℕ) : (f i).1 = i := rfl
    have card : C.card = n := by
      rw [show C = U.image f from rfl,
        Finset.card_image_of_injective _ (fun i j h => by simpa [first] using congrArg Prod.fst h)]
      simp [U]
    have inc : Increasing C := by
      intro x hx y hy ne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hij : i ≠ j := fun he => ne (congrArg f he)
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inl ⟨h, slot_strict (Finset.mem_Icc.mp hi).1 h _ _⟩
      · exact Or.inr ⟨h, slot_strict (Finset.mem_Icc.mp hj).1 h _ _⟩
    have grid : InGrid n (2 * n) C := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨lo, high⟩ := Finset.mem_Icc.mp hi
      refine ⟨lo, high, ?_, ?_⟩ <;>
        have hb : ∀ b : Bool, 1 ≤ (Slot i b).2 ∧ (Slot i b).2 ≤ 2 * n := by
          intro b
          cases b <;> simp [Slot] <;> omega
      · exact (hb _).1
      · exact (hb _).2
    have mem_slot (i : ℕ) (side : Bool) :
        Slot i side ∈ C ↔ i ∈ U ∧ decide (i ∉ S) = side := by
      constructor
      · intro h
        obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
        have hji : j = i := congrArg Prod.fst he
        subst j
        exact ⟨hj, slot_injective i he⟩
      · rintro ⟨hi, hs⟩
        exact Finset.mem_image.mpr ⟨i, hi, congrArg (Slot i) hs⟩
    have selectedL : Selected n C false = S := by
      ext i
      simp only [Selected, Finset.mem_filter, mem_slot, decide_eq_false_iff_not, not_not]
      exact ⟨fun h => h.2.2, fun h => ⟨subset h, subset h, h⟩⟩
    have selectedR : Selected n C true = U \ S := by
      ext i
      simp only [Selected, Finset.mem_filter, mem_slot, decide_eq_true_eq, Finset.mem_sdiff]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    have rightTotal : 2 * (∑ i ∈ U \ S, weights i) = T := by
      have sumEq : (∑ i ∈ U \ S, weights i) + (∑ i ∈ S, weights i) = T :=
        Finset.sum_sdiff subset
      omega
    have denomEq : (Cmax : ℚ) * (3 * (n : ℚ) - C.card) = full := by
      rw [card]
      simp only [full]
      ring
    have half_eq (part : Finset ℕ) (h : 2 * (∑ i ∈ part, weights i) = T) :
        (∑ i ∈ part, (weights i : ℚ)) = (T : ℚ) / 2 := by
      have hc : (2 : ℚ) * ((∑ i ∈ part, weights i : ℕ) : ℚ) = T := by exact_mod_cast h
      push_cast at hc
      linarith
    refine ⟨C, inc, grid, le_min ?_ ?_⟩ <;>
      unfold PartitionScore <;> rw [denomEq, thresh]
    · rw [selectedL, half_eq S balance]
    · rw [selectedR, half_eq (U \ S) rightTotal]

end FusedCoffee
