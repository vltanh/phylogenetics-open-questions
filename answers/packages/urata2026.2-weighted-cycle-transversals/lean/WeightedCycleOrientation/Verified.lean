module

public import WeightedCycleOrientation.Defs
import all WeightedCycleOrientation.Defs

public noncomputable section

open scoped BigOperators

namespace WeightedCycleOrientation

variable {I V : Type*}

/-- A subgraph's cycle rank is bounded by the indegree excess at its vertices. -/
theorem union_rank_bound [DecidableEq V] (vertices : Finset V)
    (indegree weight : V → ℕ) (arcCount components : ℕ)
    (harcs : arcCount = ∑ v ∈ vertices, indegree v)
    (hsources : components ≤ (vertices.filter fun v => indegree v = 0).card)
    (hweight : ∀ v ∈ vertices, indegree v - 1 ≤ weight v) :
    arcCount + components ≤ vertices.card + ∑ v ∈ vertices, weight v := by
  have hterm (v : V) (hv : v ∈ vertices) :
      indegree v + (if indegree v = 0 then 1 else 0) ≤ 1 + weight v := by
    have bound := hweight v hv
    split <;> omega
  calc
    _ ≤ (∑ v ∈ vertices, indegree v) + (vertices.filter fun v => indegree v = 0).card :=
      add_le_add (le_of_eq harcs) hsources
    _ = ∑ v ∈ vertices, (indegree v + if indegree v = 0 then 1 else 0) := by
      rw [Finset.card_filter, Finset.sum_add_distrib]
    _ ≤ ∑ v ∈ vertices, (1 + weight v) := Finset.sum_le_sum hterm
    _ = _ := by simp [Finset.sum_add_distrib]

theorem histogram_total [Fintype I] [Fintype V] [DecidableEq V] (rep : I → V) :
    ∑ v, histogram rep v = Fintype.card I := by
  simpa [histogram] using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset I) (Finset.univ : Finset V) rep

/-- Hall's condition for slots formed from vertex indegree excess. -/
theorem weighted_cycle_representatives [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] (cycles : I → Finset V) (weight : V → ℕ)
    (htotal : ∑ v, weight v = Fintype.card I)
    (hhall : ∀ rows : Finset I,
      rows.card ≤ ∑ v ∈ rows.biUnion cycles, weight v) :
    ∃ rep : I → V, Realizes cycles weight rep := by
  classical
  let Slot := (v : V) × Fin (weight v)
  let slots (row : Finset V) : Finset Slot := row.sigma (fun _ => Finset.univ)
  have slotsCard (row : Finset V) : (slots row).card = ∑ v ∈ row, weight v := by
    unfold slots
    rw [Finset.card_sigma]
    simp
  have unionSlots (rows : Finset I) :
      rows.biUnion (fun i => slots (cycles i)) = slots (rows.biUnion cycles) := by
    ext slot
    constructor
    · intro h
      obtain ⟨i, hi, hs⟩ := Finset.mem_biUnion.mp h
      have mem : slot.1 ∈ cycles i := (Finset.mem_sigma.mp hs).1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, mem⟩, Finset.mem_univ _⟩
    · intro h
      obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.mp (Finset.mem_sigma.mp h).1
      exact Finset.mem_biUnion.mpr ⟨i, hi,
        Finset.mem_sigma.mpr ⟨hv, Finset.mem_univ _⟩⟩
  have hHall (rows : Finset I) : rows.card ≤ (rows.biUnion fun i => slots (cycles i)).card := by
    rw [unionSlots, slotsCard]
    exact hhall rows
  obtain ⟨choice, injective, chooses⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun i => slots (cycles i))).mp hHall
  have slotCount : Fintype.card Slot = Fintype.card I := by
    simp [Slot, Fintype.card_sigma, htotal]
  have surjective : Function.Surjective choice :=
    ((Fintype.bijective_iff_injective_and_card choice).mpr ⟨injective, slotCount.symm⟩).2
  let rep : I → V := fun i => (choice i).1
  refine ⟨rep, ?_, ?_⟩
  · intro i
    have h := chooses i
    exact (Finset.mem_sigma.mp h).1
  · intro v
    unfold histogram
    calc
      _ = (slots {v}).card := by
        refine Finset.card_bij (fun i _ => choice i) ?_ ?_ ?_
        · intro i hi
          have hi' : rep i = v := (Finset.mem_filter.mp hi).2
          change (choice i).1 = v at hi'
          exact Finset.mem_sigma.mpr ⟨Finset.mem_singleton.mpr hi', Finset.mem_univ _⟩
        · exact fun i _ j _ eq => injective eq
        · intro t ht
          obtain ⟨i, eq⟩ := surjective t
          have h := (Finset.mem_sigma.mp ht).1
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eq⟩
          change (choice i).1 = v
          rw [eq]
          exact Finset.mem_singleton.mp h
      _ = weight v := by simp [slotsCard]

/-- A saturated prefix assignment is equivalent to an extending indegree profile. -/
theorem prefix_flow_iff [Fintype I] [Fintype V] [DecidableEq V]
    (cycles : I → Finset V) (capacity demand : V → ℕ) (fixed : Finset V)
    (remaining : ℕ)
    (hbudget : (∑ v ∈ fixed, demand v) + remaining = Fintype.card I)
    (hcap : ∀ v ∈ fixed, demand v ≤ capacity v) :
    (∃ rep : I → V, PrefixFlow cycles capacity demand fixed remaining rep) ↔
      ∃ weight : V → ℕ, IsProfile cycles capacity weight ∧
        (∀ v ∈ fixed, weight v = demand v) := by
  constructor
  · rintro ⟨rep, choices, fixedEq, freeCap, _⟩
    refine ⟨histogram rep, ⟨?_, rep, choices, fun _ => rfl⟩, fixedEq⟩
    intro v
    by_cases h : v ∈ fixed
    · rw [fixedEq v h]
      exact hcap v h
    · exact freeCap v h
  · rintro ⟨weight, ⟨hcap', rep, choices, counts⟩, prescribed⟩
    have eqFixed (v : V) (hv : v ∈ fixed) : histogram rep v = demand v :=
      (counts v).trans (prescribed v hv)
    refine ⟨rep, choices, eqFixed, fun v _ => (counts v).trans_le (hcap' v), ?_⟩
    have whole := Finset.sum_sdiff (f := histogram rep) (Finset.subset_univ fixed)
    rw [histogram_total] at whole
    have eqSum : (∑ v ∈ fixed, histogram rep v) = ∑ v ∈ fixed, demand v :=
      Finset.sum_congr rfl eqFixed
    rw [eqSum] at whole
    omega

theorem profiles_at_most_tuples [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] (cycles : I → Finset V) (capacity : V → ℕ) :
    (profileSet cycles capacity).card ≤ ∏ i, (cycles i).card := by
  classical
  let Assign := (i : I) → (cycles i)
  let output (rep : Assign) (v : V) : Fin (Fintype.card I + 1) :=
    ⟨histogram (fun i => (rep i).val) v,
      Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
  have subset : profileSet cycles capacity ⊆ (Finset.univ : Finset Assign).image output := by
    intro p hp
    have has : IsProfile cycles capacity (fun v => (p v).val) :=
      (Finset.mem_filter.mp hp).2
    obtain ⟨_, rep, choices, counts⟩ := has
    refine Finset.mem_image.mpr ⟨fun i => ⟨rep i, choices i⟩, Finset.mem_univ _, ?_⟩
    funext v
    exact Fin.ext (counts v)
  calc
    _ ≤ ((Finset.univ : Finset Assign).image output).card := Finset.card_le_card subset
    _ ≤ Fintype.card Assign := by simpa using (Finset.card_image_le (s := Finset.univ) (f := output))
    _ = _ := by simp [Assign, Fintype.card_pi]

theorem profiles_fpt_bound [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] (cycles : I → Finset V) (capacity : V → ℕ) (L : ℕ)
    (hsize : ∀ i, (cycles i).card ≤ L) :
    (profileSet cycles capacity).card ≤ L ^ Fintype.card I := by
  calc
    _ ≤ ∏ i, (cycles i).card := profiles_at_most_tuples cycles capacity
    _ ≤ ∏ _ : I, L := Finset.prod_le_prod (fun i _ => hsize i)
    _ = _ := by simp

/-- Counting binary profiles by shared vertices and private row choices. -/
theorem exclusive_profile_bound [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] (cycles exclusive : I → Finset V)
    (common : Finset V) (d q : ℕ)
    (hcommon : common.card ≤ d) (hcover : ∀ i, cycles i ⊆ common ∪ exclusive i)
    (hsize : ∀ i, (exclusive i).card ≤ q)
    (_hdisjoint : ∀ i j, i ≠ j → Disjoint (exclusive i) (exclusive j))
    (_hprivate : ∀ i, Disjoint (exclusive i) common) :
    (profileSet cycles (fun _ => 1)).card ≤
      ∑ s ∈ Finset.range (Fintype.card I + 1),
        (Fintype.card I).choose s * d.choose s * q ^ (Fintype.card I - s) := by
  classical
  let Choice (rows : Finset I) :=
    (common.powersetCard rows.card) × ((i : ↥(rowsᶜ)) → (exclusive i.val))
  let Code := (rows : Finset I) × Choice rows
  let decode (b : Code) (v : V) : ℕ :=
    if v ∈ b.2.1.val ∨ ∃ i : ↥(b.1ᶜ), (b.2.2 i).val = v then 1 else 0
  let asNat (p : V → Fin (Fintype.card I + 1)) (v : V) := (p v).val
  have injectiveNat : Function.Injective asNat := by
    intro a b eq
    funext v
    exact Fin.ext (congrFun eq v)
  have covers : (profileSet cycles (fun _ => 1)).image asNat ⊆
      (Finset.univ : Finset Code).image decode := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    have aProfile : IsProfile cycles (fun _ => 1) (asNat a) :=
      (Finset.mem_filter.mp ha).2
    obtain ⟨cap, rep, chooses, counts⟩ := aProfile
    have inj : Function.Injective rep := by
      intro i j eq
      have hcard : histogram rep (rep j) ≤ 1 := (counts _).trans_le (cap _)
      exact Finset.card_le_one_iff.mp hcard
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    let rows := (Finset.univ : Finset I).filter fun i => rep i ∈ common
    let shared := rows.image rep
    have shared_mem : shared ∈ common.powersetCard rows.card := by
      rw [Finset.mem_powersetCard, Finset.card_image_of_injective _ inj]
      exact ⟨by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hi).2, rfl⟩
    have private_mem (i : ↥(rowsᶜ)) : rep i.val ∈ exclusive i.val := by
      have h : rep i.val ∉ common := by simpa [rows] using i.property
      exact (Finset.mem_union.mp (hcover i.val (chooses i.val))).resolve_left h
    let code : Code := ⟨rows, ⟨⟨shared, shared_mem⟩, fun i => ⟨rep i.val, private_mem i⟩⟩⟩
    refine Finset.mem_image.mpr ⟨code, Finset.mem_univ _, ?_⟩
    funext v
    have used : (v ∈ shared ∨ ∃ i : ↥(rowsᶜ), rep i.val = v) ↔ ∃ i, rep i = v := by
      constructor
      · rintro (hm | ⟨i, hi⟩)
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
          exact ⟨i, hi⟩
        · exact ⟨i.val, hi⟩
      · rintro ⟨i, rfl⟩
        by_cases hi : i ∈ rows
        · exact Or.inl (Finset.mem_image_of_mem rep hi)
        · exact Or.inr ⟨⟨i, Finset.mem_compl.mpr hi⟩, rfl⟩
    have pos : 0 < histogram rep v ↔ ∃ i, rep i = v := by
      rw [histogram, Finset.card_pos]
      simp [Finset.Nonempty]
    change (if v ∈ shared ∨ ∃ i : ↥(rowsᶜ), rep i.val = v then 1 else 0) = asNat a v
    simp only [used, ← pos, counts]
    have hcap : asNat a v ≤ 1 := cap v
    split <;> omega
  have privateCount (rows : Finset I) :
      Fintype.card ((i : ↥(rowsᶜ)) → (exclusive i.val)) ≤ q ^ (Fintype.card I - rows.card) := by
    rw [Fintype.card_pi, ← Finset.card_compl, ← Fintype.card_coe]
    calc
      _ ≤ ∏ _ : ↥(rowsᶜ), q := Finset.prod_le_prod (fun i _ => by simpa using hsize i.val)
      _ = _ := by simp [Finset.card_compl]
  have codeCount (rows : Finset I) :
      Fintype.card (Choice rows) ≤ d.choose rows.card * q ^ (Fintype.card I - rows.card) := by
    change Fintype.card ((common.powersetCard rows.card) ×
      ((i : ↥(rowsᶜ)) → (exclusive i.val))) ≤ _
    rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard]
    exact Nat.mul_le_mul (Nat.choose_le_choose _ hcommon) (privateCount rows)
  let count (s : ℕ) := d.choose s * q ^ (Fintype.card I - s)
  calc
    _ = ((profileSet cycles (fun _ => 1)).image asNat).card :=
      (Finset.card_image_of_injective _ injectiveNat).symm
    _ ≤ ((Finset.univ : Finset Code).image decode).card := Finset.card_le_card covers
    _ ≤ Fintype.card Code := by simpa using (Finset.card_image_le (s := Finset.univ) (f := decode))
    _ = ∑ rows : Finset I, Fintype.card (Choice rows) := Fintype.card_sigma
    _ ≤ ∑ rows : Finset I, count rows.card := Finset.sum_le_sum fun rows _ => codeCount rows
    _ = ∑ s ∈ Finset.range (Fintype.card I + 1),
        ∑ _rows ∈ Finset.univ.filter (fun rows : Finset I => rows.card = s), count s := by
      symm
      apply Finset.sum_fiberwise_of_maps_to' (g := Finset.card)
      intro rows _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ rows))
    _ = _ := by
      simp [count, mul_assoc]

/-- The common-candidate count is bounded by the diagonal of an exponential series. -/
theorem overlap_binomial_bound (r d q : ℕ) (hq : 0 < q) :
    ((∑ s ∈ Finset.range (r + 1),
      r.choose s * d.choose s * q ^ (r - s) : ℕ) : ℝ) ≤
      (q : ℝ) ^ r * Real.exp (2 * Real.sqrt ((r : ℝ) * (d : ℝ) / (q : ℝ))) := by
  let u := Real.sqrt ((r : ℝ) * (d : ℝ) / (q : ℝ))
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = (r : ℝ) * (d : ℝ) / (q : ℝ) := Real.sq_sqrt (by positivity)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  let term (s : ℕ) := u ^ s / (s.factorial : ℝ)
  have hterm (s : ℕ) : 0 ≤ term s := by unfold term; positivity
  have compares (s : ℕ) (hs : s ∈ Finset.range (r + 1)) :
      ((r.choose s * d.choose s * q ^ (r - s) : ℕ) : ℝ) ≤ (q : ℝ) ^ r * (term s) ^ 2 := by
    have sr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hr := Nat.choose_le_pow_div (α := ℝ) s r
    have hd := Nat.choose_le_pow_div (α := ℝ) s d
    push_cast
    calc
      _ ≤ ((r : ℝ) ^ s / (s.factorial : ℝ)) *
          ((d : ℝ) ^ s / (s.factorial : ℝ)) * (q : ℝ) ^ (r - s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hr hd (by positivity) (by positivity)) (by positivity)
      _ = _ := by
        have huPow : (u ^ s) ^ 2 = (u ^ 2) ^ s := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        have hbalance := pow_sub_mul_pow (q : ℝ) sr
        have hqpow : (q : ℝ) ^ s ≠ 0 := by positivity
        have hfact : (s.factorial : ℝ) ≠ 0 := by positivity
        unfold term
        rw [div_pow, huPow, hu2, div_pow, mul_pow, ← hbalance]
        field_simp [hqpow, hfact]
  have hsum : 0 ≤ ∑ s ∈ Finset.range (r + 1), term s :=
    Finset.sum_nonneg fun s _ => hterm s
  rw [Nat.cast_sum]
  change _ ≤ (q : ℝ) ^ r * Real.exp (2 * u)
  calc
    _ ≤ ∑ s ∈ Finset.range (r + 1), (q : ℝ) ^ r * (term s) ^ 2 :=
      Finset.sum_le_sum compares
    _ = (q : ℝ) ^ r * ∑ s ∈ Finset.range (r + 1), (term s) ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (q : ℝ) ^ r * (∑ s ∈ Finset.range (r + 1), term s) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg fun s _ => hterm s) (by positivity)
    _ ≤ (q : ℝ) ^ r * (Real.exp u) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum (Real.sum_le_exp_of_nonneg hu _) 2)
        (by positivity)
    _ = _ := by rw [pow_two (Real.exp u), ← Real.exp_add, two_mul]

end WeightedCycleOrientation
