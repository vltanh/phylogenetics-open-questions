module

public import PartialCover.Model
import all PartialCover.Model

public noncomputable section

namespace PartialCover

open Finset
open scoped BigOperators

private def restrictWeight {S : Type*} (weight : S → ℝ) (event : S → Prop) (x : S) : ℝ := by
  classical
  exact if event x then weight x else 0

private theorem restrictWeight_nonneg {S : Type*} {weight : S → ℝ}
    (nonnegative : ∀ x, 0 ≤ weight x) (event : S → Prop) : 0 ≤ restrictWeight weight event := by
  classical
  intro x
  unfold restrictWeight
  split <;> simp [nonnegative]

private theorem mass_nonneg {S : Type*} [Fintype S] {weight : S → ℝ}
    (nonnegative : ∀ x, 0 ≤ weight x) (event : S → Prop) : 0 ≤ mass weight event :=
  sum_nonneg fun x _ => restrictWeight_nonneg nonnegative event x

/-- Decreasing events are positively associated under finite independent coordinates. -/
theorem product_measure_harris {Coordinate : Type*} [Fintype Coordinate] [DecidableEq Coordinate]
    {Cell : Coordinate → Type*} [∀ i, Fintype (Cell i)] [∀ i, LinearOrder (Cell i)]
    (weight : (i : Coordinate) → Cell i → ℝ)
    (nonnegative : ∀ i x, 0 ≤ weight i x)
    (normalized : ∀ i, ∑ x, weight i x = 1)
    (A B : ((i : Coordinate) → Cell i) → Prop)
    (lowerA : ∀ x y, x ≤ y → A y → A x)
    (lowerB : ∀ x y, x ≤ y → B y → B x) :
    mass (locusProductWeight weight) A * mass (locusProductWeight weight) B ≤
      mass (locusProductWeight weight) (fun state => A state ∧ B state) := by
  classical
  let μ := locusProductWeight weight
  have nonnegμ : ∀ x, 0 ≤ μ x := fun x => prod_nonneg fun i _ => nonnegative i (x i)
  have sumμ : ∑ x, μ x = 1 := by
    unfold μ locusProductWeight
    rw [← Fintype.prod_sum]
    simp [normalized]
  have hmod : ∀ a b, μ a * μ b = μ (a ⊓ b) * μ (a ⊔ b) := by
    intro a b
    unfold μ locusProductWeight
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : a i ≤ b i
    · simp [Pi.inf_apply, Pi.sup_apply, inf_eq_left.mpr h, sup_eq_right.mpr h]
    · have hr := le_of_not_ge h
      simp [Pi.inf_apply, Pi.sup_apply, inf_eq_right.mpr hr, sup_eq_left.mpr hr, mul_comm]
  have h := four_functions_theorem_univ
    (f₁ := restrictWeight μ A) (f₂ := restrictWeight μ B)
    (f₃ := restrictWeight μ (fun x => A x ∧ B x)) (f₄ := μ)
    (restrictWeight_nonneg nonnegμ A) (restrictWeight_nonneg nonnegμ B)
    (restrictWeight_nonneg nonnegμ _) nonnegμ (fun a b => by
      by_cases ha : A a
      · by_cases hb : B b
        · have hc : A (a ⊓ b) ∧ B (a ⊓ b) :=
            ⟨lowerA _ _ inf_le_left ha, lowerB _ _ inf_le_right hb⟩
          simpa [restrictWeight, ha, hb, hc] using (hmod a b).le
        · simpa [restrictWeight, hb] using
            mul_nonneg (restrictWeight_nonneg nonnegμ (fun x => A x ∧ B x) (a ⊓ b))
              (nonnegμ (a ⊔ b))
      · simpa [restrictWeight, ha] using
          mul_nonneg (restrictWeight_nonneg nonnegμ (fun x => A x ∧ B x) (a ⊓ b))
            (nonnegμ (a ⊔ b)))
  have h' : mass μ A * mass μ B ≤ mass μ (fun x => A x ∧ B x) * ∑ x, μ x := h
  simpa only [sumμ, mul_one] using h'

/-- Pairwise association of block-cover events yields the product lower bound. -/
theorem associated_block_product {Split State : Type*} [DecidableEq Split] [Fintype State]
    (weight : State → ℝ) (observed : Split → State → Prop)
    (coverPositive : ∀ A B : Finset Split,
      mass weight (covered observed A) * mass weight (covered observed B) ≤
        mass weight (covered observed (A ∪ B)))
    (nonnegative : ∀ x, 0 ≤ weight x) (one : ∑ x, weight x = 1)
    (blocks : Finset (Finset Split)) :
    (∏ B ∈ blocks, mass weight (covered observed B)) ≤
      mass weight (covered observed (blocks.biUnion id)) := by
  classical
  induction blocks using Finset.induction_on with
  | empty => simp [mass, covered, one]
  | @insert B blocks h ih =>
    rw [prod_insert h, biUnion_insert]
    exact (mul_le_mul_of_nonneg_left ih (mass_nonneg nonnegative _)).trans
      (coverPositive B (blocks.biUnion id))


/-- A collection of decreasing split observations admits a product of block-cover lower bounds. -/
theorem finite_completion_cover_bound
    {Coordinate Split : Type*} [DecidableEq Coordinate] [Fintype Coordinate] [DecidableEq Split]
    {Cell : Coordinate → Type*} [∀ i, Fintype (Cell i)] [∀ i, LinearOrder (Cell i)]
    (weight : (i : Coordinate) → Cell i → ℝ)
    (positive : ∀ i x, 0 ≤ weight i x)
    (normalized : ∀ i, ∑ x, weight i x = 1)
    (observed : Split → ((i : Coordinate) → Cell i) → Prop)
    (decreases : ∀ s x y, x ≤ y → observed s y → observed s x)
    (blocks : Finset (Finset Split)) :
    (∏ B ∈ blocks, mass (locusProductWeight weight) (covered observed B)) ≤
      mass (locusProductWeight weight) (covered observed (blocks.biUnion id)) := by
  classical
  apply associated_block_product
  · intro A B
    have h := product_measure_harris weight positive normalized
      (covered observed A) (covered observed B)
      (fun x y hxy hx s hs => decreases s x y hxy (hx s hs))
      (fun x y hxy hx s hs => decreases s x y hxy (hx s hs))
    have event_eq : (fun x => covered observed A x ∧ covered observed B x) =
        covered observed (A ∪ B) := by
      funext x
      apply propext
      constructor
      · rintro ⟨ha, hb⟩ s hs
        exact (mem_union.mp hs).elim (ha s) (hb s)
      · intro hAB
        exact ⟨fun s hs => hAB s (mem_union_left _ hs),
          fun s hs => hAB s (mem_union_right _ hs)⟩
    rwa [event_eq] at h
  · exact fun x => prod_nonneg fun i _ => positive i (x i)
  · unfold locusProductWeight
    rw [← Fintype.prod_sum]
    simp [normalized]

private def indicator (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

private theorem mass_eq_sum_indicator {S : Type*} [Fintype S]
    (weight : S → ℝ) (event : S → Prop) :
    mass weight event = ∑ x, weight x * indicator (event x) := by
  classical
  unfold mass
  exact sum_congr rfl fun x _ => by
    by_cases hx : event x <;> simp [indicator, hx]

private theorem indicator_all {Split : Type*} (P : Split → Prop) (block : Finset Split) :
    (∏ s ∈ block, indicator (P s)) = indicator (∀ s ∈ block, P s) := by
  classical
  by_cases h : ∀ s ∈ block, P s
  · rw [show indicator (∀ s ∈ block, P s) = 1 by exact ite_eq_left h]
    exact prod_eq_one fun s hs => by simp [indicator, h s hs]
  · push Not at h
    obtain ⟨s, hs, hbad⟩ := h
    have hzero : indicator (P s) = 0 := by simp [indicator, hbad]
    have hnot : ¬ ∀ t ∈ block, P t := fun hall => hbad (hall s hs)
    simpa [indicator, hnot] using (prod_eq_zero hs hzero)

/-- Inclusion-exclusion counts the mass on which every member of a block is observed. -/
theorem exact_block_inclusion_exclusion {Split State : Type*}
    [DecidableEq Split] [Fintype State]
    (weight : State → ℝ) (observed : Split → State → Prop) (block : Finset Split) :
    mass weight (covered observed block) =
      ∑ miss ∈ block.powerset, (-1 : ℝ) ^ miss.card *
        mass weight (allMissed observed miss) := by
  classical
  have hstate : ∀ x,
      indicator (covered observed block x) =
        ∑ miss ∈ block.powerset, (-1 : ℝ) ^ miss.card * indicator (allMissed observed miss x) := by
    intro x
    rw [covered, ← indicator_all]
    have hcomplement : ∀ s, indicator (observed s x) = 1 - indicator (¬ observed s x) := by
      intro s
      by_cases h : observed s x <;> simp [indicator, h]
    simp only [hcomplement]
    simpa [allMissed, indicator_all] using
      (prod_sub (fun _ => (1 : ℝ)) (fun s => indicator (¬ observed s x)) block)
  simp only [mass_eq_sum_indicator, hstate, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun miss _ => sum_congr rfl fun x _ => by ring

private theorem unclipped_union_le_prod {ι : Type*} (failure : ι → ℝ) (s : Finset ι)
    (hrange : ∀ i, 0 ≤ failure i ∧ failure i ≤ 1) :
    1 - ∑ i ∈ s, failure i ≤ ∏ i ∈ s, (1 - failure i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ha0 := (hrange a).1
    have ha1 := (hrange a).2
    have hs0 : 0 ≤ ∑ i ∈ s, failure i := sum_nonneg fun i _ => (hrange i).1
    calc
      _ ≤ (1 - failure a) * (1 - ∑ i ∈ s, failure i) := by
        nlinarith [mul_nonneg ha0 hs0]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ha1)

theorem topology_free_product_improves {n : ℕ} (failure : Fin n → ℝ)
    (range_bound : ∀ i, 0 ≤ failure i ∧ failure i ≤ 1) :
    max 0 (1 - ∑ i, failure i) ≤ ∏ i, (1 - failure i) :=
  max_le (prod_nonneg fun i _ => sub_nonneg.mpr (range_bound i).2)
    (unclipped_union_le_prod failure univ range_bound)


/-- With at least two nonzero miss probabilities, the product strictly improves the union bound. -/
theorem topology_free_product_strict {n : ℕ} (hn : 2 ≤ n) (failure : Fin n → ℝ)
    (interior : ∀ i, 0 < failure i ∧ failure i < 1) :
    max 0 (1 - ∑ i, failure i) < ∏ i, (1 - failure i) := by
  classical
  apply max_lt
  · exact prod_pos fun i _ => sub_pos.mpr (interior i).2
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let rest := univ.erase a
  have ha : a ∉ rest := notMem_erase _ _
  have hb : b ∈ rest := mem_erase.mpr ⟨by
    intro h
    have hv := congrArg Fin.val h
    simp [a, b] at hv, mem_univ _⟩
  have hfull : insert a rest = univ := insert_erase (mem_univ _)
  have hs0 : 0 < ∑ i ∈ rest, failure i :=
    sum_pos' (fun i _ => (interior i).1.le) ⟨b, hb, (interior b).1⟩
  have ha0 := (interior a).1
  have ha1 := (interior a).2
  have hunion := unclipped_union_le_prod failure rest
    (fun i => ⟨(interior i).1.le, (interior i).2.le⟩)
  rw [← hfull, sum_insert ha, prod_insert ha]
  calc
    _ < (1 - failure a) * (1 - ∑ i ∈ rest, failure i) := by
      nlinarith [mul_pos ha0 hs0]
    _ ≤ _ := mul_le_mul_of_nonneg_left hunion (sub_nonneg.mpr ha1.le)

theorem rank_dominated_product {n : ℕ}
    (count : Fin n → ℕ) (rankBound : ∀ i, count i ≤ i.val + 2)
    (lower : ℕ → ℝ) (decreases : Antitone lower) (nonnegative : ∀ i, 0 ≤ lower i) :
    (∏ i : Fin n, lower (i.val + 2)) ≤ ∏ i : Fin n, lower (count i) :=
  Finset.prod_le_prod₀ (fun i _ => nonnegative (i.val + 2)) (fun i _ => decreases (rankBound i))

theorem coupled_count_recursion {S : Type*} [Preorder S]
    (left right : S → ℕ) (quantile : ℕ → S → ℕ)
    (leftMonotone : Monotone left) (rightMonotone : Monotone right)
    (countMonotone : ∀ state, Monotone (fun n => quantile n state))
    (uniformMonotone : ∀ n, Monotone (quantile n)) :
    Monotone (fun state => quantile (left state + right state) state) :=
  fun _ _ h => (uniformMonotone _ h).trans
    (countMonotone _ (Nat.add_le_add (leftMonotone h) (rightMonotone h)))


/-- The mass of an event at every independent locus is its one-locus mass to the locus count. -/
theorem all_loci_mass {S : Type*} [Fintype S] (loci : ℕ) (weight : S → ℝ)
    (event : S → Prop) :
    mass (fun sample : Fin loci → S => ∏ i, weight (sample i))
      (fun sample => ∀ i, event (sample i)) = mass weight event ^ loci := by
  classical
  unfold mass
  rw [Fintype.sum_pow]
  refine sum_congr rfl fun sample _ => ?_
  by_cases h : ∀ i, event (sample i)
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hp : (∏ j : Fin loci, if event (sample j) then weight (sample j) else 0) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [hi])
    simp [h, hp]

private theorem weighted_shift (f w : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    (∑ i ∈ range (n + 1), f i * (w i - c)) =
      (∑ i ∈ range (n + 1), f i * w i) - (∑ i ∈ range (n + 1), f i) * c := by
  simp only [mul_sub, sum_sub_distrib, sum_mul]

private theorem weighted_le_of_prefix {f g : ℕ → ℝ} (prefix_le : greaterCount f g)
    (n : ℕ) (w : ℕ → ℝ) (hw : Antitone w) (nonnegative : ∀ i ≤ n, 0 ≤ w i) :
    (∑ i ∈ range (n + 1), f i * w i) ≤ ∑ i ∈ range (n + 1), g i * w i := by
  induction n generalizing w with
  | zero =>
    have h := prefix_le 0
    simp only [Nat.zero_add, range_one, sum_singleton] at h ⊢
    exact mul_le_mul_of_nonneg_right h (nonnegative 0 (by simp))
  | succ n ih =>
    have hshift := ih (fun i => w i - w (n + 1))
      (fun _ _ h => sub_le_sub_right (hw h) _)
      (fun i h => sub_nonneg.mpr (hw (Nat.le_succ_of_le h)))
    rw [weighted_shift, weighted_shift] at hshift
    have hext := mul_le_mul_of_nonneg_right (prefix_le (n + 1))
      (nonnegative (n + 1) le_rfl)
    rw [sum_range_succ f (n + 1), sum_range_succ g (n + 1), add_mul, add_mul] at hext
    rw [sum_range_succ (fun i => f i * w i) (n + 1),
        sum_range_succ (fun i => g i * w i) (n + 1)]
    linarith

private theorem weighted_le_of_normalized {f g : ℕ → ℝ} (prefix_le : greaterCount f g)
    (n : ℕ) (htotal : (∑ i ∈ range (n + 1), f i) = ∑ i ∈ range (n + 1), g i)
    (w : ℕ → ℝ) (hw : Antitone w) :
    (∑ i ∈ range (n + 1), f i * w i) ≤ ∑ i ∈ range (n + 1), g i * w i := by
  have h := weighted_le_of_prefix prefix_le n (fun i => w i - w n)
    (fun _ _ h => sub_le_sub_right (hw h) _) (fun i hi => sub_nonneg.mpr (hw hi))
  rwa [weighted_shift, weighted_shift, htotal, sub_le_sub_iff_right] at h

private theorem merge_prefix (f sister : ℕ → ℝ) (kernel : ℕ → ℕ → ℝ) (n m r : ℕ) :
    (∑ b ∈ range (r + 1), mergeMass f sister kernel n m b) =
    ∑ i ∈ range (n + 1), f i *
      (∑ j ∈ range (m + 1), sister j * ∑ b ∈ range (r + 1), kernel (i + j) b) := by
  unfold mergeMass
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by ring

/-- Replacing one child by a stochastically larger count preserves that order after the stem. -/
theorem count_order_after_merge (f f' sister : ℕ → ℝ) (n m : ℕ)
    (hf : normalizedMass f n) (hf' : normalizedMass f' n)
    (hs : ∀ i, 0 ≤ sister i) (worse : greaterCount f f')
    (kernel : ℕ → ℕ → ℝ)
    (kernelMonotone : ∀ a b, a ≤ b → greaterCount (kernel b) (kernel a)) :
    greaterCount (mergeMass f sister kernel n m) (mergeMass f' sister kernel n m) := by
  intro r
  rw [merge_prefix, merge_prefix]
  apply weighted_le_of_normalized worse n (hf.2.2.trans hf'.2.2.symm)
  intro a b hab
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (kernelMonotone _ _ (Nat.add_le_add_right hab j) r) (hs j)

theorem paired_root_factor_monotone (loci : ℕ) (p q p' q' : ℝ)
    (hP : p ≤ p') (hQ : q ≤ q') (hP' : p' ≤ 1) (hQ' : q' ≤ 1) :
    rootFactor loci p q ≤ rootFactor loci p' q' := by
  unfold rootFactor
  apply sub_le_sub_left
  apply pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) _ loci
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

theorem paired_root_factor_is_union (loci : ℕ) (p q : ℝ) :
    rootFactor loci p q = completionFactor loci (1 - (1 - p) * (1 - q)) := by
  simp [rootFactor, completionFactor]

theorem frontier_retains_worst (feasible retained : Set Profile)
    (retainedFeasible : retained ⊆ feasible)
    (retainsWorse : ∀ p ∈ feasible, ∃ q ∈ retained, Adverse q p)
    (outer : Profile → ℝ)
    (outerMonotone : ∀ p q, Adverse p q → outer p ≤ outer q)
    (guarantee : ℝ) :
    (∀ p ∈ retained, guarantee ≤ outer p) ↔
      ∀ p ∈ feasible, guarantee ≤ outer p := by
  constructor
  · intro h p hp
    obtain ⟨q, hq, horder⟩ := retainsWorse p hp
    exact (h q hq).trans (outerMonotone q p horder)
  · exact fun h p hp => h p (retainedFeasible hp)

theorem partial_topology_improves {T : Type*} (refinements further : Set T)
    (restricts : further ⊆ refinements) (score : T → ℝ) (bound : ℝ)
    (before : ∀ tree ∈ refinements, bound ≤ score tree) :
    ∀ tree ∈ further, bound ≤ score tree :=
  fun tree h => before tree (restricts h)

/-- For the six-tip example, each unresolved triple contributes a cherry and a root side. -/
theorem six_tip_root_clades_threshold :
    (completionFactor 4 (1 / 2)) ^ 2 * rootFactor 4 (13 / 32) (13 / 32) < 9 / 10 ∧
    9 / 10 ≤ (completionFactor 5 (1 / 2)) ^ 2 * rootFactor 5 (13 / 32) (13 / 32) := by
  norm_num [completionFactor, rootFactor]

end PartialCover
