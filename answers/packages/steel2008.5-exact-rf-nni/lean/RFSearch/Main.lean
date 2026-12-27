module

public import RFSearch.Defs

public section

open scoped BigOperators

namespace RFSearch

open Polynomial

private noncomputable def closureLinear : Poly →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun n => LinearMap.mulRight ℝ (moment n)

private theorem closure_as_linear (p : Poly) : closure p = closureLinear p := rfl

private theorem closure_monomial (k : ℕ) (a : ℝ) :
    closure (C a * X^k) = a * moment k := by
  rw [C_mul_X_pow_eq_monomial]
  change (monomial k a).sum (fun i c => c * moment i) = a * moment k
  exact Polynomial.sum_monomial_index a _ (zero_mul _)

theorem closure_interpolation (h : ℕ) (p : Poly) (hp : p.natDegree ≤ h) :
    closureValues h p = closure p := by
  let nodes (j : Fin (h+1)) : ℝ := j.val
  have hinj : Set.InjOn nodes (↑(Finset.univ : Finset (Fin (h + 1))) : Set (Fin (h + 1))) := by
    intro i _ j _ hij
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at hij
    exact_mod_cast hij
  have bound : p.degree < ((Finset.univ : Finset (Fin (h + 1))).card : ℕ) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)
  have hp' := Lagrange.eq_interpolate hinj bound
  have hb (j : Fin (h+1)) : Lagrange.basis Finset.univ nodes j = basis h j := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, basis, nodes, one_div]
  conv_rhs => rw [hp']
  simp only [Lagrange.interpolate_apply, hb, closure_as_linear, map_sum, ← smul_eq_C_mul,
    map_smul, smul_eq_mul, closureValues, nodes]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private def joinStates (offset : ℕ) (l r : List Term) : List Term :=
  l.flatMap fun a => r.map fun b => (offset + a.1 + b.1, a.2 * b.2)

private theorem sum_flat_map {α R : Type*} [AddMonoid R] (l : List α) (f : α → List R) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem polynomial_join (offset : ℕ) (l r : List Term) :
    polynomialOfStates (joinStates offset l r) =
      X^offset * polynomialOfStates l * polynomialOfStates r := by
  have together (a b : Term) :
      C (a.2 * b.2) * X^(offset + a.1 + b.1) =
        (X^offset * (C a.2 * X^a.1)) * (C b.2 * X^b.1) := by
    rw [map_mul, pow_add, pow_add]
    ac_rfl
  simp only [joinStates, polynomialOfStates, List.map_flatMap, List.map_map, sum_flat_map]
  change (l.map fun a => (r.map fun b =>
    C (a.2 * b.2) * X^(offset + a.1 + b.1)).sum).sum = _
  simp only [together, List.sum_map_mul_left, List.sum_map_mul_right]

private theorem closure_states (l : List Term) :
    closure (polynomialOfStates l) = (l.map fun a => a.2 * moment a.1).sum := by
  rw [closure_as_linear, polynomialOfStates, map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  exact closure_monomial a.1 a.2

theorem branch_expansion (x : ℝ) (b : Branch) :
    polynomialOfStates (cutStates x b) = branchFactor x b := by
  induction b with
  | leaf => simp [cutStates, polynomialOfStates, branchFactor]
  | vertex l r ihl ihr =>
    let opened := joinStates 1 (cutStates x l) (cutStates x r)
    change polynomialOfStates (opened ++ opened.map (fun a => (0, x * moment a.1 * a.2))) =
      (X * branchFactor x l * branchFactor x r) +
        C (x * closure (X * branchFactor x l * branchFactor x r))
    have hop : polynomialOfStates opened = X * branchFactor x l * branchFactor x r := by
      simp only [opened, polynomial_join, pow_one, ihl, ihr]
    rw [← hop]
    have mapped : polynomialOfStates (opened.map (fun a => (0, x * moment a.1 * a.2))) =
        C (x * closure (polynomialOfStates opened)) := by
      rw [closure_states]
      calc
        _ = (opened.map fun a => C (x * (a.2 * moment a.1))).sum := by
          unfold polynomialOfStates
          rw [List.map_map]
          apply congrArg List.sum
          apply List.map_congr_left
          intro a _
          simp only [Function.comp_apply, pow_zero, mul_one]
          congr 1
          ring
        _ = C ((opened.map fun a => x * (a.2 * moment a.1)).sum) := by
          rw [map_list_sum, List.map_map]
          rfl
        _ = _ := by rw [List.sum_map_mul_left]
    simpa only [polynomialOfStates, List.map_append, List.sum_append] using
      congrArg (fun z => polynomialOfStates opened + z) mapped

private theorem sum_map_add_terms {α R : Type*} [AddCommMonoid R] (l : List α) (f g : α → R) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_assoc, add_left_comm]

private theorem central_sums (x : ℝ) (l r : List Term) :
    (l.map fun i => (r.map fun j =>
        i.2 * j.2 * (moment (i.1 + j.1) + x * moment i.1 * moment j.1)).sum).sum =
      closure (polynomialOfStates (joinStates 0 l r)) +
        x * closure (polynomialOfStates l) * closure (polynomialOfStates r) := by
  simp only [closure_states, joinStates, List.map_flatMap, List.map_map, sum_flat_map]
  change (l.map fun i => (r.map fun j =>
      i.2 * j.2 * (moment (i.1 + j.1) + x * moment i.1 * moment j.1)).sum).sum =
    (l.map fun i => (r.map fun j => i.2 * j.2 * moment (0 + i.1 + j.1)).sum).sum +
      x * (l.map fun i => i.2 * moment i.1).sum * (r.map fun j => j.2 * moment j.1).sum
  have split (i j : Term) :
      i.2 * j.2 * (moment (i.1 + j.1) + x * moment i.1 * moment j.1) =
        i.2 * j.2 * moment (i.1 + j.1) + (x * (i.2 * moment i.1)) * (j.2 * moment j.1) := by
    ring
  simp only [Nat.zero_add, split, sum_map_add_terms, List.sum_map_mul_left, List.sum_map_mul_right]

theorem central_factorization (x : ℝ) (a b c d : Branch) :
    let A := branchFactor x a
    let B := branchFactor x b
    let C := branchFactor x c
    let D := branchFactor x d
    cutSum x a b c d =
      closure (Polynomial.X ^ 2 * A * B * C * D) +
        x * pairClosure A B * pairClosure C D := by
  let left := joinStates 1 (cutStates x a) (cutStates x b)
  let right := joinStates 1 (cutStates x c) (cutStates x d)
  have reduce : cutSum x a b c d =
      (left.map fun i => (right.map fun j =>
        i.2 * j.2 * (moment (i.1 + j.1) + x * moment i.1 * moment j.1)).sum).sum := by
    simp only [cutSum, left, right, joinStates, List.map_flatMap, List.map_map, sum_flat_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    apply congrArg List.sum
    apply List.map_congr_left
    intro l _
    change i.2 * j.2 * k.2 * l.2 * centralClosedFactor x (i.1 + j.1) (k.1 + l.1) =
      (i.2 * j.2) * (k.2 * l.2) *
        (moment ((1 + i.1 + j.1) + (1 + k.1 + l.1)) +
          x * moment (1 + i.1 + j.1) * moment (1 + k.1 + l.1))
    unfold centralClosedFactor
    rw [show i.1 + j.1 + (k.1 + l.1) + 2 = (1 + i.1 + j.1) + (1 + k.1 + l.1) by omega,
      show i.1 + j.1 + 1 = 1 + i.1 + j.1 by omega,
      show k.1 + l.1 + 1 = 1 + k.1 + l.1 by omega]
    ring
  dsimp only
  rw [reduce, central_sums, polynomial_join]
  simp only [left, right, polynomial_join, pow_zero, pow_one, one_mul, branch_expansion, pairClosure]
  congr 2
  rw [pow_two]
  ac_rfl

theorem normalized_swap_delta (q : ℝ) (_hq : 0 < q) (a b c d : Branch) :
    let x := 1/q-1
    let A := branchFactor x a
    let B := branchFactor x b
    let C := branchFactor x c
    let D := branchFactor x d
    scaledNormalizer q a c b d - scaledNormalizer q a b c d =
      q^(a.count+b.count+c.count+d.count+1) * x *
        (pairClosure A C * pairClosure B D - pairClosure A B * pairClosure C D) := by
  let x := 1/q-1
  dsimp only
  unfold scaledNormalizer
  have shared : X^2 * branchFactor x a * branchFactor x c * branchFactor x b *
      branchFactor x d = X^2 * branchFactor x a * branchFactor x b * branchFactor x c *
        branchFactor x d := by ac_rfl
  change q^(a.count+c.count+b.count+d.count+1) * cutSum x a c b d -
    q^(a.count+b.count+c.count+d.count+1) * cutSum x a b c d = _
  rw [central_factorization, central_factorization]
  rw [shared, show a.count+c.count+b.count+d.count+1 = a.count+b.count+c.count+d.count+1 by omega]
  ring

theorem four_region_predicate {A : Type} (regions : Fin 4 → Set A)
    (selected : Set A) :
    nniChanged regions selected ↔ nontrivialQuartetPattern regions selected := by
  constructor
  · intro h
    obtain ⟨a, ha, ha'⟩ := h 0
    obtain ⟨b, hb, hb'⟩ := h 1
    obtain ⟨c, hc, hc'⟩ := h 2
    obtain ⟨d, hd, hd'⟩ := h 3
    exact ⟨a, b, c, d, ha, hb, hc, hd, ha', hb', hc', hd'⟩
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, ha', hb', hc', hd'⟩ i
    fin_cases i
    · exact ⟨a, ha, ha'⟩
    · exact ⟨b, hb, hb'⟩
    · exact ⟨c, hc, hc'⟩
    · exact ⟨d, hd, hd'⟩

private theorem card_insert_sdiff {ι : Type} [DecidableEq ι]
    (shared observed : Finset ι) (a : ι) (ha : a ∉ shared) :
    ((insert a shared \ observed).card) =
      (shared \ observed).card + (if a ∈ observed then 0 else 1) := by
  by_cases h : a ∈ observed
  · have eq : insert a shared \ observed = shared \ observed := by
      ext t
      by_cases ht : t = a <;> simp [ht, h]
    simp [eq, h]
  · have eq : insert a shared \ observed = insert a (shared \ observed) := by
      ext t
      by_cases ht : t = a <;> simp [ht, h]
    rw [eq, Finset.card_insert_of_notMem]
    · simp [h]
    · simp [ha]

theorem likelihood_ratio_of_swap {ι : Type} [DecidableEq ι]
    (shared observed : Finset ι) (oldSplit newSplit : ι)
    (hold : oldSplit ∉ shared) (hnew : newSplit ∉ shared)
    (q oldZ newZ : ℝ) (hq : 0 < q) (ho : 0 < oldZ) (hn : 0 < newZ) :
    (q ^ ((insert newSplit shared \ observed).card) / newZ) /
      (q ^ ((insert oldSplit shared \ observed).card) / oldZ) =
        swapRatio q oldZ newZ (decide (oldSplit ∈ observed))
          (decide (newSplit ∈ observed)) := by
  rw [card_insert_sdiff shared observed oldSplit hold, card_insert_sdiff shared observed newSplit hnew]
  have hpow : q ^ (shared \ observed).card ≠ 0 := (pow_pos hq _).ne'
  by_cases hi : oldSplit ∈ observed <;> by_cases hj : newSplit ∈ observed <;>
    simp only [swapRatio, hi, hj, ite_true, ite_false, decide_true, decide_false, pow_add, pow_zero, pow_one, Bool.false_eq_true] <;>
    field_simp [hq.ne', ho.ne', hn.ne', hpow]

theorem finite_strict_search {A : Type} [Fintype A]
    (value : A → ℝ) (adjacent : A → A → Prop) (start : A) :
    ∃ t, Relation.ReflTransGen
      (fun a b => adjacent a b ∧ value a < value b) start t ∧
        ∀ u, adjacent t u → value u ≤ value t := by
  classical
  let reaches (t : A) := Relation.ReflTransGen
    (fun a b => adjacent a b ∧ value a < value b) start t
  let seen := Finset.univ.filter reaches
  have start_mem : start ∈ seen := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  obtain ⟨t, ht, hbest⟩ := Finset.exists_max_image seen value ⟨start, start_mem⟩
  have htrace : reaches t := (Finset.mem_filter.mp ht).2
  refine ⟨t, htrace, ?_⟩
  intro u hu
  by_contra! hi
  have hvisited : reaches u := .tail htrace ⟨hu, hi⟩
  exact (not_le_of_gt hi) (hbest u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvisited⟩))

theorem equal_weight_reversal :
    (2 : ℚ) * (77/80)^19 < 1 := by
  norm_num

end RFSearch
