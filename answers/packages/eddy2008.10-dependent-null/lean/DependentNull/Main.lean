module
public import DependentNull.Defs

@[expose] public section

set_option autoImplicit false

namespace DependentNull

open scoped BigOperators
open MeasureTheory Finset

private theorem forward_backward_pairing {A Q : Type*} [Fintype Q]
    (m : Machines A Q) (x : List A) (v : Q → ℝ) :
    (∑ i, (x.foldl (fun w a => row w (m.matrix a)) v) i * m.terminal i) =
      ∑ i, v i * backward m x i := by
  induction x generalizing v with
  | nil => rfl
  | cons a x ih =>
    rw [List.foldl_cons, ih, backward]
    simp only [row, col, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Section 2, the specified latent-regime and copying null gives a probability law. -/
theorem regime_normalizes {A Q : Type*} [Fintype A] [Fintype Q] [DecidableEq A]
    (r : Regimes A Q) (valid : r.Valid) (n : ℕ) :
    (∑ x : Fin n → A, weight (regimeMachine r) (List.ofFn x)) = 1 ∧
      ∀ x : Fin n → A, 0 < weight (regimeMachine r) (List.ofFn x) := by
  classical
  obtain ⟨initial_nonneg, initial_sum, move_nonneg, move_sum, comp_pos, comp_sum, copy⟩ := valid
  let machine := regimeMachine r
  let emission (state : Q × Option A) (a : A) : ℝ :=
    match state.2 with
    | none => r.comp state.1 a
    | some b => (if a = b then r.copy state.1 else 0) + (1 - r.copy state.1) * r.comp state.1 a
  have matrix (a : A) (s t : Q × Option A) :
      machine.matrix a s t = if t.2 = some a then r.move s.1 t.1 * emission s a else 0 := by
    rcases s with ⟨i, last⟩
    rcases t with ⟨j, next⟩
    rfl
  have letters (s : Q × Option A) : ∑ a, emission s a = 1 := by
    rcases s with ⟨i, prev | b⟩
    · exact comp_sum i
    · simp only [emission, Finset.sum_add_distrib, ← Finset.mul_sum, comp_sum,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one]
      ring
  have emission_pos (s : Q × Option A) (a : A) : 0 < emission s a := by
    rcases s with ⟨i, prev | b⟩
    · exact comp_pos i a
    · have tail_pos : 0 < (1 - r.copy i) * r.comp i a :=
        mul_pos (sub_pos.mpr (copy i).2) (comp_pos i a)
      have repeat_nonneg : 0 ≤ (if a = b then r.copy i else 0) := by
        split <;> simp [(copy i).1]
      exact add_pos_of_nonneg_of_pos repeat_nonneg tail_pos
  have row_nonneg (a : A) (s t : Q × Option A) : 0 ≤ machine.matrix a s t := by
    rw [matrix]
    split
    · exact mul_nonneg (move_nonneg _ _) (emission_pos _ _).le
    · exact le_rfl
  have row_sum (a : A) (s : Q × Option A) : ∑ t, machine.matrix a s t = emission s a := by
    rw [Fintype.sum_prod_type]
    simp only [matrix, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_mul, move_sum, one_mul]
  have starts : ∑ s, machine.initial s = 1 := by
    rw [Fintype.sum_prod_type]
    simpa [machine, regimeMachine, Fintype.sum_option] using initial_sum
  have starts_nonneg (s : Q × Option A) : 0 ≤ machine.initial s := by
    rcases s with ⟨i, prev | b⟩
    · exact initial_nonneg i
    · exact le_rfl
  have pair (x : List A) : weight machine x = ∑ s, machine.initial s * backward machine x s :=
    forward_backward_pairing machine x machine.initial
  have backward_total (n : ℕ) (s : Q × Option A) :
      ∑ x : Fin n → A, backward machine (List.ofFn x) s = 1 := by
    induction n generalizing s with
    | zero => simp [backward, machine, regimeMachine]
    | succ n ih =>
      rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => A)) _ _ (fun _ => rfl),
        Fintype.sum_prod_type]
      calc
        _ = ∑ a : A, ∑ t, machine.matrix a s t := by
          apply Finset.sum_congr rfl
          intro a _
          simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, backward, col]
          rw [Finset.sum_comm]
          simp only [← Finset.mul_sum, ih, mul_one]
        _ = 1 := by simp only [row_sum, letters]
  have backward_pos (x : List A) : ∀ s, 0 < backward machine x s := by
    induction x with
    | nil => intro s; exact zero_lt_one
    | cons a x ih =>
      intro s
      have some_positive : ∃ t, 0 < machine.matrix a s t := by
        by_contra! none_positive
        have nonpos := Finset.sum_nonpos (s := Finset.univ) (fun t _ => none_positive t)
        rw [row_sum] at nonpos
        exact (not_le_of_gt (emission_pos s a)) nonpos
      obtain ⟨t, ht⟩ := some_positive
      rw [backward]
      apply Finset.sum_pos'
      · exact fun j _ => mul_nonneg (row_nonneg a s j) (ih j).le
      · exact ⟨t, Finset.mem_univ _, mul_pos ht (ih t)⟩
  have initial_positive : ∃ s, 0 < machine.initial s := by
    by_contra! none_positive
    have nonpos := Finset.sum_nonpos (s := Finset.univ) (fun s _ => none_positive s)
    linarith
  constructor
  · change ∑ x : Fin n → A, weight machine (List.ofFn x) = 1
    simp only [pair]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, backward_total, mul_one, starts]
  · intro x
    change 0 < weight machine (List.ofFn x)
    rw [pair]
    apply Finset.sum_pos'
    · exact fun s _ => mul_nonneg (starts_nonneg s) (backward_pos _ s).le
    · obtain ⟨s, hs⟩ := initial_positive
      exact ⟨s, Finset.mem_univ _, mul_pos hs (backward_pos _ s)⟩

private theorem grams_step {A : Type*} (k : ℕ) (pre tail : List A) (a : A)
    (length : pre.length = k) :
    grams (k + 1) (pre ++ a :: tail) =
      (pre ++ [a]) :: grams (k + 1) ((pre ++ [a]).drop 1 ++ tail) := by
  have shifted : (pre ++ [a]).drop 1 ++ tail = (pre ++ a :: tail).drop 1 := by
    rw [← List.drop_append_of_le_length (by simp : 1 ≤ (pre ++ [a]).length)]
    simp
  have first : (pre ++ a :: tail).take (k + 1) = pre ++ [a] := by
    have eq : pre ++ a :: tail = (pre ++ [a]) ++ tail := by simp
    rw [eq, List.take_append_of_le_length (by simp [length])]
    simp [length]
  rw [shifted]
  unfold grams
  have size : (pre ++ a :: tail).length + 1 - (k + 1) = tail.length + 1 := by
    simp [length]
  have size' : ((pre ++ a :: tail).drop 1).length + 1 - (k + 1) = tail.length := by
    simp [length]
  rw [size, size', List.range_succ_eq_map]
  simp only [List.map_cons, List.drop_zero, first, List.map_map, Function.comp_def,
    List.drop_drop, Nat.add_comm, Nat.succ_eq_add_one]

private noncomputable def gramWeight {A : Type*} (step : List A → A → ℝ)
    (k : ℕ) (gram : List A) : ℝ :=
  match gram.getLast? with
  | none => 1
  | some a => step (gram.take k) a

private theorem suffix_as_product {A : Type*} (step : List A → A → ℝ) (k : ℕ)
    (pre tail : List A) (length : pre.length = k) :
    markovSuffix step k pre tail =
      ((grams (k + 1) (pre ++ tail)).map (gramWeight step k)).prod := by
  induction tail generalizing pre with
  | nil => simp [markovSuffix, grams, length]
  | cons a tail ih =>
    have cut : pre.length + 1 - k = 1 := by omega
    rw [markovSuffix, cut, grams_step _ _ _ _ length]
    have hlen : ((pre ++ [a]).drop 1).length = k := by simp [length]
    rw [ih _ hlen, List.map_cons, List.prod_cons]
    congr 1
    unfold gramWeight
    rw [List.getLast?_append]
    simp [length]

/-- Proposition 1, homogeneous Markov laws are constant in each type. -/
theorem markov_same_type {A : Type*} [DecidableEq A] (k : ℕ) (x y : List A)
    (hx : SameType k x y) (μ : List A → ℝ) (r : List A → A → ℝ) :
    markovWeight μ r k x = markovWeight μ r k y := by
  obtain ⟨same_length, same_prefix, counts⟩ := hx
  by_cases enough : k ≤ x.length
  · have enough' : k ≤ y.length := by omega
    unfold markovWeight
    rw [suffix_as_product _ _ _ _ (by simp [List.length_take, Nat.min_eq_left enough]),
      suffix_as_product _ _ _ _ (by simp [List.length_take, Nat.min_eq_left enough']),
      List.take_append_drop, List.take_append_drop, same_prefix]
    have perm := List.perm_iff_count.mpr counts
    rw [(perm.map (gramWeight r k)).prod_eq]
  · have same : x = y := by
      simpa [List.take_of_length_le (by omega : x.length ≤ k),
        List.take_of_length_le (by omega : y.length ≤ k)] using same_prefix
    rw [same]

/-- Proposition 1, finite mixtures remain constant in each type. -/
theorem mixture_same_type {A J : Type*} [DecidableEq A] [Fintype J]
    (k : ℕ) (x y : List A) (h : SameType k x y)
    (mix : J → ℝ) (init : J → List A → ℝ) (step : J → List A → A → ℝ) :
    (∑ j, mix j * markovWeight (init j) (step j) k x) =
      ∑ j, mix j * markovWeight (init j) (step j) k y := by
  simp_rw [markov_same_type k x y h]

/-- Proposition 1, integrating over any fixed mixing law preserves equality in a type. -/
theorem integrated_mixture_same_type {A J : Type*} [DecidableEq A]
    [MeasurableSpace J] (measure : MeasureTheory.Measure J)
    (k : ℕ) (x y : List A) (h : SameType k x y)
    (init : J → List A → ℝ) (step : J → List A → A → ℝ) :
    (∫ j, markovWeight (init j) (step j) k x ∂measure) =
      ∫ j, markovWeight (init j) (step j) k y ∂measure := by
  simp_rw [markov_same_type k x y h]

/-- Section 3, backward masses are exact sums over legal suffixes. -/
theorem suffix_mass {A Q : Type*} [DecidableEq A] [Fintype Q]
    (m : Machines A Q) (alphabet : Finset A) (next : A → Finset (List A))
    (i : Q) :
    suffixSum m (AllowedWords next alphabet) i =
      ∑ a ∈ alphabet, col (m.matrix a) (suffixSum m (next a)) i := by
  classical
  have disjoint : (alphabet : Set A).PairwiseDisjoint
      (fun a => (next a).image (List.cons a)) := by
    intro a _ b _ different
    refine Finset.disjoint_left.mpr ?_
    intro word ha hb
    obtain ⟨xa, _, eq⟩ := Finset.mem_image.mp ha
    obtain ⟨xb, _, eq'⟩ := Finset.mem_image.mp hb
    exact different (List.cons.inj (eq.trans eq'.symm)).1
  unfold suffixSum AllowedWords
  rw [Finset.sum_biUnion disjoint]
  apply Finset.sum_congr rfl
  intro a member
  rw [Finset.sum_image (fun x _ y _ h => (List.cons.inj h).2)]
  simp only [backward, col, Finset.mul_sum]
  exact Finset.sum_comm

/-- Section 3, componentwise envelopes propagate through nonnegative matrices. -/
theorem suffix_envelope {A Q : Type*} [DecidableEq A] [Fintype Q]
    (m : Machines A Q) (hm : Nonnegative m) (alphabet : Finset A)
    (next : A → Finset (List A)) (l u : A → Q → ℝ) (lo hi : Q → ℝ)
    (hb : ∀ a ∈ alphabet, ∀ x ∈ next a, ∀ i, l a i ≤ backward m x i ∧ backward m x i ≤ u a i)
    (hb' : ∀ a ∈ alphabet, ∀ i, lo i ≤ col (m.matrix a) (l a) i ∧
       col (m.matrix a) (u a) i ≤ hi i) :
    ∀ word ∈ AllowedWords next alphabet, ∀ i,
      lo i ≤ backward m word i ∧ backward m word i ≤ hi i := by
  classical
  intro word h i
  obtain ⟨a, ha, ha'⟩ := Finset.mem_biUnion.mp h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha'
  rw [backward]
  refine ⟨(hb' a ha i).1.trans ?_, le_trans ?_ (hb' a ha i).2⟩
  all_goals
    apply Finset.sum_le_sum
    intro j _
    first
    | exact mul_le_mul_of_nonneg_left (hb a ha x hx j).1 (hm.2.2 a i j)
    | exact mul_le_mul_of_nonneg_left (hb a ha x hx j).2 (hm.2.2 a i j)

/-- Theorem 2, a pair of cross-product comparisons certifies a cylinder. -/
theorem prefix_classify {X : Type*} (C : Finset X) (h r : X → ℝ) (x : X)
    (rpos : 0 < r x) (hn : 0 ≤ h x) (hlo hhi rlo rhi : ℝ)
    (bounds : ∀ y ∈ C, hlo ≤ h y ∧ h y ≤ hhi ∧ rlo ≤ r y ∧ r y ≤ rhi) :
    ((hlo * r x ≥ h x * rhi) → ∀ y ∈ C, Tail h r x y) ∧
      ((hhi * r x < h x * rlo) → ∀ y ∈ C, ¬ Tail h r x y) := by
  constructor
  · intro good y hy
    exact (mul_le_mul_of_nonneg_left (bounds y hy).2.2.2 hn).trans
      (good.trans (mul_le_mul_of_nonneg_right (bounds y hy).1 rpos.le))
  · intro bad y hy pass
    have left := mul_le_mul_of_nonneg_right (bounds y hy).2.1 rpos.le
    have right := mul_le_mul_of_nonneg_left (bounds y hy).2.2.1 hn
    exact (not_lt_of_ge pass) (left.trans_lt (bad.trans_le right))

/-- Theorem 2, the prefix partition certifies a finite-budget p-value interval. -/
theorem prefix_interval {X : Type*} [DecidableEq X] (C yes no pending : Finset X)
    (h r : X → ℝ) (x : X) (part : Partition C yes no pending)
    (hn : ∀ y, 0 ≤ r y) (hp : 0 < total C r)
    (pass : ∀ y ∈ yes, Tail h r x y) (fail : ∀ y ∈ no, ¬ Tail h r x y) :
    total yes r / total C r ≤ pval C h r x ∧
      pval C h r x ≤ (total yes r + total pending r) / total C r := by
  classical
  let tail := C.filter (Tail h r x)
  have down : yes ⊆ tail := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨by rw [← part.2.2.2]; simp [hy], pass y hy⟩
  have up : tail ⊆ yes ∪ pending := by
    intro y hy
    obtain ⟨hc, ht⟩ := Finset.mem_filter.mp hy
    rw [← part.2.2.2] at hc
    rcases Finset.mem_union.mp hc with hn' | hp'
    · rcases Finset.mem_union.mp hn' with hy | hno
      · exact Finset.mem_union_left _ hy
      · exact (fail y hno ht).elim
    · exact Finset.mem_union_right _ hp'
  have lo := Finset.sum_le_sum_of_subset_of_nonneg down (fun y _ _ => hn y)
  have hi := Finset.sum_le_sum_of_subset_of_nonneg up (fun y _ _ => hn y)
  rw [Finset.sum_union part.2.1] at hi
  exact ⟨div_le_div_of_nonneg_right lo hp.le, div_le_div_of_nonneg_right hi hp.le⟩

/-- Theorem 2, inclusive weighted ranks with ties give valid p-values. -/
theorem pval_valid {X : Type*} (C : Finset X) (h r : X → ℝ)
    (hn : ∀ x ∈ C, 0 ≤ r x) (hp : 0 < total C r)
    (bound : X → ℝ) (hle : ∀ x ∈ C, pval C h r x ≤ bound x)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (by classical exact total (C.filter (fun x => bound x ≤ γ)) r / total C r) ≤ γ := by
  classical
  let accepted := C.filter (fun x => bound x ≤ γ)
  let positive := accepted.filter (fun x => 0 < r x)
  have same : total accepted r = total positive r := by
    unfold total
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hout
    have not_pos : ¬ 0 < r x := fun h => hout (Finset.mem_filter.mpr ⟨hx, h⟩)
    exact le_antisymm (le_of_not_gt not_pos) (hn x (Finset.mem_filter.mp hx).1)
  change total accepted r / total C r ≤ γ
  rw [same]
  by_cases hnonempty : positive.Nonempty
  · obtain ⟨v, hv, minimal⟩ :=
      Finset.exists_min_image positive (fun x => h x / r x) hnonempty
    have rv : 0 < r v := (Finset.mem_filter.mp hv).2
    obtain ⟨vc, vb⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hv).1
    have subset : positive ⊆ C.filter (Tail h r v) := by
      intro y hy
      have ry : 0 < r y := (Finset.mem_filter.mp hy).2
      have yc := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
      have le_ratio := minimal y hy
      exact Finset.mem_filter.mpr ⟨yc, (div_le_div_iff₀ rv ry).mp le_ratio⟩
    exact (div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg subset fun y hy _ => hn y (Finset.mem_filter.mp hy).1)
      hp.le).trans ((hle v vc).trans vb)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hnonempty]
    simpa [total] using hγ

/-- Equation (4), conditional likelihood e-value valid including null zeros. -/
theorem conditional_evalue {X : Type*} (C : Finset X) (h r : X → ℝ)
    (hh : ∀ x ∈ C, 0 ≤ h x) (_hr : ∀ x ∈ C, 0 ≤ r x)
    (hpos : 0 < total C h) (rpos : 0 < total C r) :
    (∑ x ∈ C, (r x / total C r) * conditionalE C h r x) ≤ 1 := by
  calc
    _ ≤ ∑ x ∈ C, h x / total C h := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases zero : r x = 0
      · simpa [zero] using div_nonneg (hh x hx) hpos.le
      · have hC : total C h ≠ 0 := hpos.ne'
        have rC : total C r ≠ 0 := rpos.ne'
        unfold conditionalE
        apply le_of_eq
        field_simp
    _ = _ := by
      rw [← Finset.sum_div]
      exact div_self hpos.ne'

/-- Section 4, the false-positive inflation factor at the iid tail. -/
theorem alternating_inflation (m : ℕ) (q : ℝ) (_hm : 0 < m) :
    alternatingMass q m / alternatingMass (1 / 2) m = (2*q) ^ (2*m - 1) := by
  simp only [alternatingMass, ← div_pow]
  congr 1
  ring

end DependentNull
