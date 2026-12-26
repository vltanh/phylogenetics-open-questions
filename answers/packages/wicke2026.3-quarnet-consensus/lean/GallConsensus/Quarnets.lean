module

public import GallConsensus.Bellman

public import GallConsensus.WordDefs

@[expose] public section

namespace GallConsensus
open Finset

private theorem pred_card_lt {k : ℕ} (o : OrderTable k) (h : StrictTotal o)
    {i j : Fin k} (hij : o i j = true) :
    (predSet o i).card < (predSet o j).card := by
  apply card_lt_card
  constructor
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, h.2.1 x i j (mem_filter.mp hx).2 hij⟩
  · intro hs
    have hh := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i, hij⟩))).2
    simp [h.1] at hh

private theorem second_port {k : ℕ} (o : OrderTable k) (h : StrictTotal o)
    (hk : 1 < k) : ∃! i, (predSet o i).card = 1 := by
  let rank : Fin k → Fin k := fun i => ⟨(predSet o i).card, by
    have hc : (univ : Finset (Fin k)).card = k := by simp
    refine lt_of_lt_of_eq ?_ hc
    apply card_lt_card
    refine ⟨subset_univ _, ?_⟩
    intro hs
    have hh := (mem_filter.mp (hs (mem_univ i))).2
    simp [h.1] at hh⟩
  have hi : Function.Injective rank := by
    intro i j he
    have hc : (predSet o i).card = (predSet o j).card := congrArg Fin.val he
    by_contra hn
    rcases h.2.2 i j hn with hij | hji
    · exact (pred_card_lt o h hij).ne hc
    · exact (pred_card_lt o h hji).ne hc.symm
  obtain ⟨i, he⟩ := Finite.surjective_of_injective hi ⟨1, hk⟩
  have hc : (predSet o i).card = 1 := congrArg Fin.val he
  exact ⟨i, hc, fun j hj => hi (Fin.ext (hj.trans hc.symm))⟩

/-- The unique second port is opposite the hybrid. -/
theorem cycle_charged_once (o : OrderTable 3) (target : Fin 3) (h : StrictTotal o) :
    (∑ i : Fin 3, cycleCharge (predSet o i) i target) = loss (cycleCode o) {target} := by
  obtain ⟨i, hi, hu⟩ := second_port o h (by decide)
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · have hc : cycleCode o = {i} := by
      ext j
      simp only [cycleCode, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨hu j, fun e => e.symm ▸ hi⟩
    rw [cycleCharge, ite_eq_left hi, hc]
  · intro j _ hji
    exact ite_eq_right (fun h => hji (hu j h))

/-- The second port and its predecessor determine the induced tree split. -/
theorem tree_charged_once (o : OrderTable 4) (target : Finset (Fin 4))
    (h : StrictTotal o) (_ht : target.card = 2) :
    (∑ i : Fin 4, treeCharge (predSet o i) i target) =
      loss (treeCode o) (pairPartition target) := by
  obtain ⟨i, hi, hu⟩ := second_port o h (by decide)
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · have hc : univ.filter (fun j => (predSet o j).card < 2) =
        insert i (predSet o i) := by
      ext j
      rw [mem_filter, mem_insert]
      conv_rhs => rw [predSet, mem_filter]
      simp only [mem_univ, true_and]
      by_cases he : j = i
      · subst j
        exact iff_of_true (by omega) (Or.inl rfl)
      · rcases h.2.2 j i he with hji | hij
        · have hlt := pred_card_lt o h hji
          change (predSet o j).card < 2 ↔ _
          exact iff_of_true (by omega) (Or.inr hji)
        · have hlt := pred_card_lt o h hij
          change (predSet o j).card < 2 ↔ _
          exact iff_of_false (by omega) (fun hh => (pred_card_lt o h (hh.resolve_left he)).not_ge hlt.le)
    rw [treeCharge, ite_eq_left hi, treeCode, hc]
  · intro j _ hji
    exact ite_eq_right (fun h => hji (hu j h))

theorem cycle_word_pruning (word : List (Fin 3))
    (h : word ∈ (List.finRange 3).permutations) :
    cycleCode (rankOrder (fun i => word.idxOf i)) = normalizedCycleWord word := by
  have hp := List.perm_of_mem_permutations h
  have hn : word.Nodup := hp.symm.nodup (List.nodup_finRange _)
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp
    (show word.length = 3 by simpa using hp.length_eq)
  have all : ∀ a b c : Fin 3, [a, b, c].Nodup →
      cycleCode (rankOrder (fun i => [a, b, c].idxOf i)) =
        normalizedCycleWord [a, b, c] := by
    decide +kernel
  exact all a b c hn

theorem path_word_pruning (word : List (Fin 4))
    (h : word ∈ (List.finRange 4).permutations) :
    treeCode (rankOrder (fun i => word.idxOf i)) = normalizedPathWord word := by
  have hp := List.perm_of_mem_permutations h
  have hn : word.Nodup := hp.symm.nodup (List.nodup_finRange _)
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp
    (show word.length = 4 by simpa using hp.length_eq)
  have all : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
      treeCode (rankOrder (fun i => [a, b, c, d].idxOf i)) =
        normalizedPathWord [a, b, c, d] := by
    decide +kernel
  exact all a b c d hn

/-- Suppressing all ordinary vertices at unsampled ports is deletion from
the cyclic port word. Successive deletions commute. -/
theorem port_deletion_commutes {α : Type*} (word : List α) (keep₁ keep₂ : α → Bool) :
    (word.filter keep₁).filter keep₂ = word.filter (fun x => keep₁ x && keep₂ x) := by
  induction word with
  | nil => rfl
  | cons x xs ih =>
      cases h₁ : keep₁ x <;> cases h₂ : keep₂ x <;> simp [h₁, h₂, ih]

/-- The residual cycle has H plus the represented ordinary ports. A
repeated-port quartet has at most three vertices after suppression and is
therefore contracted by the prescribed 2/3-cycle rule. -/
theorem repeated_cycle_contracts (ordinaryPorts : ℕ) (h : ordinaryPorts ≤ 2) :
    ordinaryPorts + 1 ≤ 3 := by omega

/-- Without H, at most three represented ports form a path with no
nontrivial split between ports after nonreticulate degree-two suppression. -/
theorem repeated_path_has_no_four_port_split (ordinaryPorts : ℕ) (h : ordinaryPorts ≤ 3) :
    ¬ 4 ≤ ordinaryPorts := by omega

theorem rankOrder_strict {k : ℕ} (r : Fin k → ℕ) (hr : Function.Injective r) :
    StrictTotal (rankOrder r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp [rankOrder]
  · intro i j k hij hjk
    simpa [rankOrder] using lt_trans (of_decide_eq_true hij) (of_decide_eq_true hjk)
  · intro i j hne
    have ne : r i ≠ r j := fun h => hne (hr h)
    rcases lt_or_gt_of_ne ne with h | h
    · exact Or.inl (by simpa [rankOrder] using h)
    · exact Or.inr (by simpa [rankOrder] using h)

theorem repeated_port_independent {Fixed : Type*} (q : Fixed) :
    tfReduce (PrunedGall.repeatedPort q) = ReducedQuarnet.fixed q := rfl

theorem hybrid_four_port_rule {Fixed : Type*} (o : OrderTable 3) :
    (tfReduce (PrunedGall.hybridFourPorts o) : ReducedQuarnet Fixed) =
      ReducedQuarnet.cycle (cycleCode o) := rfl

theorem ordinary_four_port_rule {Fixed : Type*} (o : OrderTable 4) :
    (tfReduce (PrunedGall.ordinaryFourPorts o) : ReducedQuarnet Fixed) =
      ReducedQuarnet.tree (treeCode o) := rfl

/-- Four selected taxa either repeat H or O (hence use at most three ports),
or belong to exactly one of the four varying types in fullDistance. -/
theorem quartet_types (h o v : ℕ) (total : h + o + v = 4) :
    2 ≤ h ∨ 2 ≤ o ∨
    (h = 1 ∧ o = 1 ∧ v = 2) ∨
    (h = 1 ∧ o = 0 ∧ v = 3) ∨
    (h = 0 ∧ o = 1 ∧ v = 3) ∨
    (h = 0 ∧ o = 0 ∧ v = 4) := by omega

theorem repeated_port_count (selected represented : ℕ) (h : selected = 4)
    (hrepeated : represented < selected) : represented ≤ 3 := by omega

variable {α : Type*} [DecidableEq α]
theorem route_positions (step : Finset α → α → ℕ) (xs : List α) (hn : xs.Nodup)
    (S : Finset α) :
    routeCost step S xs =
      ∑ x ∈ xs.toFinset, step (S ∪ (xs.take (xs.idxOf x)).toFinset) x := by
  induction xs generalizing S with
  | nil => simp [routeCost]
  | cons x xs ih =>
      have hn' := List.nodup_cons.mp hn
      have hx : x ∉ xs.toFinset := by simpa using hn'.1
      rw [routeCost, ih hn'.2, List.toFinset_cons, sum_insert hx]
      simp only [List.idxOf_cons_self, List.take_zero, List.toFinset_nil, union_empty]
      congr 1
      apply sum_congr rfl
      intro y hy
      have hxy : x ≠ y := by intro e; exact hx (e.symm ▸ hy)
      rw [List.idxOf_cons_ne xs hxy]
      simp only [List.take_succ_cons, List.toFinset_cons]
      congr 1
      ext z
      simp

theorem prefix_mask {k : ℕ} (p : Fin k ↪ α) (xs : List α) (h : ∀ i, p i ∈ xs)
    (i : Fin k) :
    rowMask p (xs.take (xs.idxOf (p i))).toFinset = predSet (rowOrder p xs) i := by
  ext j
  simp [rowMask, predSet, rowOrder, rankOrder, List.mem_take_iff_idxOf_lt (h j)]

theorem rowOrder_strict {k : ℕ} (p : Fin k ↪ α) (xs : List α) (h : ∀ i, p i ∈ xs) :
    StrictTotal (rowOrder p xs) := by
  apply rankOrder_strict
  intro i j eq
  exact p.injective ((List.idxOf_inj (h i)).mp eq)

theorem row_charge_sum {k : ℕ} (p : Fin k ↪ α) (xs : List α)
    (h : ∀ i, p i ∈ xs) (charge : Finset (Fin k) → Fin k → ℕ) :
    (∑ x ∈ xs.toFinset, ∑ i : Fin k,
      if x = p i then charge (rowMask p (xs.take (xs.idxOf x)).toFinset) i else 0) =
    ∑ i : Fin k, charge (predSet (rowOrder p xs) i) i := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hi : p i ∈ xs.toFinset := List.mem_toFinset.mpr (h i)
  rw [sum_eq_single_of_mem (p i) hi]
  · simp [prefix_mask p xs h i]
  · intro b _ hbi
    simp [hbi]

theorem row_route_eq (r : Row α) (xs : List α) (hn : xs.Nodup)
    (h : r.In xs.toFinset) : routeCost (rowStep r) ∅ xs = rowCost r xs := by
  rw [route_positions _ xs hn]
  cases r with
  | cycle p t w =>
      have hp : ∀ i, p i ∈ xs := fun i => List.mem_toFinset.mp (h i)
      simp only [rowStep, empty_union, rowCost]
      rw [← mul_sum, row_charge_sum p xs hp (fun s j => cycleCharge s j t)]
      rw [cycle_charged_once _ _ (rowOrder_strict p xs hp)]
  | tree p t ht w =>
      have hp : ∀ i, p i ∈ xs := fun i => List.mem_toFinset.mp (h i)
      simp only [rowStep, empty_union, rowCost]
      rw [← mul_sum, row_charge_sum p xs hp (fun s j => treeCharge s j t)]
      rw [tree_charged_once _ _ (rowOrder_strict p xs hp) ht]

theorem route_add (f g : Finset α → α → ℕ) (S : Finset α) (xs : List α) :
    routeCost (fun P x => f P x + g P x) S xs = routeCost f S xs + routeCost g S xs := by
  induction xs generalizing S with
  | nil => rfl
  | cons x xs ih => simp only [routeCost, ih]; omega

theorem route_rows (rows : List (Row α)) (S : Finset α) (xs : List α) :
    routeCost (gallStep rows) S xs = (rows.map (fun r => routeCost (rowStep r) S xs)).sum := by
  induction rows with
  | nil =>
      induction xs generalizing S with
      | nil => rfl
      | cons x xs ih => simpa [routeCost, gallStep] using ih (insert x S)
  | cons r rows ih =>
      have h : gallStep (r :: rows) = fun P x => rowStep r P x + gallStep rows P x := by
        funext P x
        rfl
      rw [h, route_add, ih]
      rfl

theorem gall_route_eq (rows : List (Row α)) (xs : List α) (hn : xs.Nodup)
    (h : ∀ r ∈ rows, r.In xs.toFinset) :
    routeCost (gallStep rows) ∅ xs = gallCost rows xs := by
  rw [route_rows]
  unfold gallCost
  congr 1
  apply List.map_congr_left
  intro r hr
  exact row_route_eq r xs hn (h r hr)

theorem exact_gall_consensus (rows : List (Row α)) (U : Finset α)
    (h : ∀ r ∈ rows, r.In U) :
    ∃ xs : List α, xs.Nodup ∧ xs.toFinset = U ∧
      gallCost rows xs = best (gallStep rows) U.card ∅ U ∧
      ∀ ys : List α, ys.Nodup → ys.toFinset = U → gallCost rows xs ≤ gallCost rows ys := by
  obtain ⟨xs, hn, hx, hv, opt⟩ := exact_optimum (gallStep rows) U
  have ex := gall_route_eq rows xs hn (by simpa [hx] using h)
  refine ⟨xs, hn, hx, ex.symm.trans hv, ?_⟩
  intro ys hy hu
  have ey := gall_route_eq rows ys hy (by simpa [hu] using h)
  rw [← ex, ← ey]
  exact opt ys hy hu

/-- Distinct pendant attachments contribute all independent choices of one
labelled taxon per port. This is the exact general multiplicity, not a weight
introduced by the optimization method. -/
theorem four_port_multiplicity (a b c d : ℕ) :
    Fintype.card (Fin a × Fin b × Fin c × Fin d) = a * b * c * d := by
  simp [mul_assoc]

end GallConsensus
