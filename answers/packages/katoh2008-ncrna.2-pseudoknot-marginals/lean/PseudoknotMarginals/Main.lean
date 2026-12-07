module

public import PseudoknotMarginals.Defs

@[expose] public section

open scoped BigOperators
namespace PseudoknotMarginalsChallenge
open PseudoknotMarginals Finset

theorem partition_positive (n width : ℕ) (weight : ℕ → ℕ → ℚ)
    (nonneg : ∀ i j, 0 ≤ weight i j) : 0 < partition n width weight := by
  have hempty : ∅ ∈ ensemble n width weight := by simp [ensemble, Admissible]
  have hW : ∀ m ∈ ensemble n width weight, 0 ≤ matchingWeight weight m :=
    fun m _ => prod_nonneg (fun e _ => nonneg e.1.val e.2.val)
  have h := single_le_sum hW hempty
  simp only [matchingWeight, prod_empty] at h
  exact zero_lt_one.trans_le h

private theorem next_mask_bounded (n width : ℕ) (weight : ℕ → ℕ → ℚ) (i mask : ℕ)
    (hm : mask ∈ range (2 ^ width)) (edge : Option ℕ)
    (he : edge ∈ destinations n width weight i mask) :
    nextMask i mask edge ∈ range (2 ^ width) := by
  rw [mem_range] at hm ⊢
  cases edge with
  | none =>
    dsimp [nextMask]
    omega
  | some j =>
    have hmem : j ∈ (range n).filter (fun j =>
        i < j ∧ j - i ≤ width ∧ ¬mask.testBit 0 ∧
          ¬mask.testBit (j - i) ∧ 0 < weight i j) := by
      simpa [destinations, mem_insert, mem_image] using he
    have hexponent := ((mem_filter.mp hmem).2).2.1
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hexponent
    dsimp [nextMask]
    omega

theorem frontier_layer_balance (n width : ℕ) (weight : ℕ → ℕ → ℚ) (i steps : ℕ) :
    (∑ target ∈ range (2 ^ width),
      forward n width weight (i + 1) target *
        backward n width weight steps (i + 1) target) =
    ∑ source ∈ range (2 ^ width), forward n width weight i source *
      backward n width weight (steps + 1) i source := by
  let masks := range (2 ^ width)
  let contribution (source : ℕ) (edge : Option ℕ) (target : ℕ) :=
    if nextMask i source edge = target then
      forward n width weight i source * stepWeight weight i edge *
        backward n width weight steps (i + 1) target
    else 0
  calc
    _ = ∑ target ∈ masks, ∑ source ∈ masks,
        ∑ edge ∈ destinations n width weight i source, contribution source edge target := by
      simp only [forward, sum_mul, ite_mul, zero_mul, contribution, masks]
    _ = ∑ source ∈ masks, ∑ edge ∈ destinations n width weight i source,
        ∑ target ∈ masks, contribution source edge target := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      apply sum_congr rfl
      intro source hs
      simp only [backward, mul_sum]
      apply sum_congr rfl
      intro edge he
      have hnext : nextMask i source edge ∈ masks :=
        next_mask_bounded n width weight i source hs edge he
      simp only [contribution, sum_ite_eq, hnext, ite_true, mul_assoc]

theorem frontier_forward_backward (n width : ℕ) (weight : ℕ → ℕ → ℚ) :
    forward n width weight n 0 = backward n width weight n 0 0 := by
  have hzero : 0 ∈ range (2 ^ width) := mem_range.mpr (by positivity)
  have sweep (steps i : ℕ) :
      (∑ mask ∈ range (2 ^ width),
        forward n width weight i mask * backward n width weight steps i mask) =
        forward n width weight (i + steps) 0 := by
    induction steps generalizing i with
    | zero => simp [backward, mul_ite, sum_ite_eq', hzero]
    | succ steps ih =>
      rw [← frontier_layer_balance, ih]
      rw [show i + 1 + steps = i + (steps + 1) by omega]
  have h := sweep n 0
  simpa only [forward, ite_mul, one_mul, zero_mul, sum_ite_eq', hzero, ite_true,
    Nat.zero_add] using h.symm

private theorem crossing_ensemble :
    ensemble 4 2 crossingWeights =
      ({∅, {e4}, {f4}, {e4, f4}} : Finset (Matching 4)) := by
  ext m
  constructor
  · intro hm
    have ha := (mem_filter.mp hm).2
    have hsub : m ⊆ {e4, f4} := by
      intro e he
      have hp := (ha.1 e he).2.2
      obtain ⟨a, b⟩ := e
      fin_cases a <;> fin_cases b <;> simp_all [crossingWeights, e4, f4]
    by_cases he : e4 ∈ m <;> by_cases hf : f4 ∈ m
    · have heq : m = {e4, f4} := Finset.Subset.antisymm hsub (by
        intro e he'
        simp only [mem_insert, mem_singleton] at he'
        obtain rfl | rfl := he' <;> assumption)
      simp [heq]
    · have heq : m = {e4} := Finset.Subset.antisymm (by
        intro e he'
        have h := hsub he'
        simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl
        · simp
        · exact (hf he').elim) (by simpa using he)
      simp [heq]
    · have heq : m = {f4} := Finset.Subset.antisymm (by
        intro e he'
        have h := hsub he'
        simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl
        · exact (he he').elim
        · simp) (by simpa using hf)
      simp [heq]
    · have heq : m = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro e he'
        have hm' := hsub he'
        simp only [mem_insert, mem_singleton] at hm'
        rcases hm' with rfl | rfl
        · exact he he'
        · exact hf he')
      simp [heq]
  · intro hm
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals
      rw [ensemble, mem_filter]
      exact ⟨mem_univ _, by decide⟩

theorem crossing_frontier_fixture :
    forward 4 2 crossingWeights 4 0 = partition 4 2 crossingWeights ∧
    partition 4 2 crossingWeights = 16 ∧
    frontPairMass 2 crossingWeights e4 = pairMass 2 crossingWeights e4 ∧
    frontPairMass 2 crossingWeights f4 = pairMass 2 crossingWeights f4 ∧
    pairMass 2 crossingWeights e4 = 12 ∧ pairMass 2 crossingWeights f4 = 12 := by
  have hZ : partition 4 2 crossingWeights = 16 := by
    unfold partition
    rw [crossing_ensemble]
    decide +kernel
  have he : pairMass 2 crossingWeights e4 = 12 := by
    unfold pairMass
    rw [crossing_ensemble]
    decide +kernel
  have hf : pairMass 2 crossingWeights f4 = 12 := by
    unfold pairMass
    rw [crossing_ensemble]
    decide +kernel
  rw [hZ, he, hf]
  decide +kernel

theorem four_way_marginal_invariance {n m : ℕ}
    (p p' : Fin n → Fin n → ℚ) (a : Fin n → Fin m → ℚ)
    (q q' : Fin m → Fin m → ℚ) (hp : p = p') (hq : q = q')
    (i : Fin n) (k : Fin m) :
    fourWay p a q i k = fourWay p' a q' i k := by
  rw [hp, hq]

theorem four_endpoint_ambiguity :
    (∀ e : Edge 4, edgeMarginal cooccur e = edgeMarginal alternate e) ∧
    (∑ m : Matching 4, cooccur m) = 1 ∧
    (∑ m : Matching 4, alternate m) = 1 ∧
    crossingMass cooccur = 1 / 2 ∧ crossingMass alternate = 0 := by
  have co (g : Matching 4 → ℚ) :
      (∑ m : Matching 4, cooccur m * g m) =
      (1 / 2 : ℚ) * g ∅ + (1 / 2 : ℚ) * g {e4, f4} := by
    have mass (m : Matching 4) : cooccur m =
        (if m = ∅ then (1 / 2 : ℚ) else 0) + (if m = {e4, f4} then 1 / 2 else 0) := by
      have hd : (∅ : Matching 4) ≠ {e4, f4} := by decide
      by_cases h₀ : m = ∅
      · subst m
        simp [cooccur, hd]
      · by_cases h₁ : m = {e4, f4} <;> simp [cooccur, h₀, h₁]
    simp only [mass, add_mul, sum_add_distrib, ite_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true]
  have alt (g : Matching 4 → ℚ) :
      (∑ m : Matching 4, alternate m * g m) =
      (1 / 2 : ℚ) * g {e4} + (1 / 2 : ℚ) * g {f4} := by
    have mass (m : Matching 4) : alternate m =
        (if m = {e4} then (1 / 2 : ℚ) else 0) + (if m = {f4} then 1 / 2 else 0) := by
      have hd : ({e4} : Matching 4) ≠ {f4} := by decide
      by_cases h₀ : m = {e4}
      · subst m
        simp [alternate, hd]
      · have hdiff : f4 ≠ e4 := by decide
        by_cases h₁ : m = {f4} <;> simp [alternate, h₀, h₁, hdiff]
    simp only [mass, add_mul, sum_add_distrib, ite_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e
    have hco := co (fun m => if e ∈ m then 1 else 0)
    have halt := alt (fun m => if e ∈ m then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at hco halt
    unfold edgeMarginal
    rw [hco, halt]
    have hdiff : e4 ≠ f4 := by decide
    by_cases he : e = e4
    · subst e
      simp [hdiff]
    · by_cases hf : e = f4
      · subst e
        simp [he]
      · simp [he, hf]
  · have h := co (fun _ => 1)
    norm_num at h
    exact h
  · have h := alt (fun _ => 1)
    norm_num at h
    exact h
  · have hco := co (fun m => if ∃ e ∈ m, ∃ f ∈ m, Crosses e f then 1 else 0)
    have hcross : ∃ e ∈ ({e4, f4} : Matching 4), ∃ f ∈ ({e4, f4} : Matching 4), Crosses e f := by decide
    simp only [mul_ite, mul_one, mul_zero] at hco
    unfold crossingMass
    rw [hco, ite_eq_left hcross]
    simp
  · have halt := alt (fun m => if ∃ e ∈ m, ∃ f ∈ m, Crosses e f then 1 else 0)
    have he : ¬∃ e ∈ ({e4} : Matching 4), ∃ f ∈ ({e4} : Matching 4), Crosses e f := by decide
    have hf : ¬∃ e ∈ ({f4} : Matching 4), ∃ f ∈ ({f4} : Matching 4), Crosses e f := by decide
    simp only [mul_ite, mul_one, mul_zero] at halt
    unfold crossingMass
    rw [halt, ite_eq_right he, ite_eq_right hf]
    norm_num

end PseudoknotMarginalsChallenge
