module

public import BlobSupport.Model
import all BlobSupport.Model

public noncomputable section

open scoped BigOperators

namespace BlobSupport
attribute [local instance] Classical.propDecidable

theorem centre_move {V : Type*} {C : V → Type*}
    (toward : V → V → V) (accept : (u : V) → C u → V → Prop)
    (choice : (u : V) → C u) (v p : V) (different : v ≠ p)
    (nextPort : toward v p = p)
    (otherPorts : ∀ u, u ≠ v → u ≠ p → toward u v = toward u p)
    (hv : centre toward accept choice v) :
    centre toward accept choice p ↔ accept v (choice v) p := by
  constructor
  · intro hp
    simpa [nextPort] using hp v different
  · intro steps u hup
    by_cases huv : u = v
    · subst u
      simpa [nextPort] using steps
    · rw [← otherPorts u huv hup]
      exact hv u huv

theorem unique_canonical_centre {V : Type*} [Finite V] {C : V → Type*}
    (toward : V → V → V) (parent : V → Option V) (depth : V → ℕ)
    (accept : (u : V) → C u → V → Prop) (choice : (u : V) → C u)
    (towardParent : ∀ v p, parent v = some p → toward v p = p)
    (depthParent : ∀ v p, parent v = some p → depth p < depth v)
    (awayFromEdge : ∀ v p, parent v = some p → ∀ u, u ≠ v → u ≠ p →
      toward u v = toward u p)
    (compare : ∀ v u, v ≠ u →
      (∃ p, parent v = some p ∧ toward v u = p) ∨
      (∃ p, parent u = some p ∧ toward u v = p)) :
    (∃ v, centre toward accept choice v) ↔ ∃! v, owner toward parent accept choice v := by
  constructor
  · intro existsCentre
    let centres : Set V := {v | centre toward accept choice v}
    obtain ⟨v, hv, minimum⟩ := Set.exists_min_image centres depth (Set.toFinite centres) existsCentre
    have ownerV : owner toward parent accept choice v := by
      refine ⟨hv, ?_⟩
      intro p hp haccept
      have smaller := depthParent v p hp
      have different : v ≠ p := fun eq => (Nat.ne_of_lt smaller) (congrArg depth eq.symm)
      have centreP := (centre_move toward accept choice v p different
        (towardParent v p hp) (awayFromEdge v p hp) hv).mpr haccept
      exact (Nat.not_lt_of_ge (minimum p centreP)) smaller
    refine ⟨v, ownerV, ?_⟩
    intro u ownerU
    by_contra ne
    rcases compare u v ne with ⟨p, hp, ht⟩ | ⟨p, hp, ht⟩
    · exact ownerU.2 p hp (ht ▸ ownerV.1 u ne)
    · exact ownerV.2 p hp (ht ▸ ownerU.1 v (Ne.symm ne))
  · rintro ⟨v, hv, _⟩
    exact ⟨v, hv.1⟩

theorem partition_by_owner {V : Type*} [Fintype V] {C : V → Type*}
    [∀ u, Fintype (C u)] [Fintype ((u : V) → C u)]
    (toward : V → V → V) (parent : V → Option V)
    (accept : (u : V) → C u → V → Prop) (w : Sigma C → ℚ)
    (uniqueOwner : ∀ choice : (u : V) → C u, (∃ v, centre toward accept choice v) ↔
      ∃! v, owner toward parent accept choice v) :
    partition toward accept w =
      ∑ v, ∏ u, localMass (localCondition toward parent accept v) w u := by
  classical
  have ownerConditions (choice : (u : V) → C u) (v : V) :
      owner toward parent accept choice v ↔
        ∀ u, localCondition toward parent accept v u (choice u) := by
    constructor
    · intro hv u
      by_cases eq : u = v
      · subst u
        simpa [localCondition] using hv.2
      · simpa [localCondition, eq] using hv.1 u eq
    · intro h
      exact ⟨fun u ne => by simpa [localCondition, ne] using h u,
        by simpa [localCondition] using h v⟩
  have factor (v : V) :
      (∏ u, localMass (localCondition toward parent accept v) w u) =
        ∑ choice : (u : V) → C u,
          if owner toward parent accept choice v then mass w choice else 0 := by
    unfold localMass
    rw [Finset.prod_univ_sum]
    have univChoices : (Fintype.piFinset fun u : V => (Finset.univ : Finset (C u))) =
        (Finset.univ : Finset ((u : V) → C u)) := by
      ext choice
      simp
    rw [univChoices]
    refine Finset.sum_congr rfl fun choice _ => ?_
    by_cases h : owner toward parent accept choice v
    · rw [ite_eq_left h, mass]
      exact Finset.prod_congr rfl
        fun u _ => ite_eq_left ((ownerConditions choice v).mp h u)
    · rw [ite_eq_right h]
      have hn := mt (ownerConditions choice v).mpr h
      push Not at hn
      obtain ⟨u, hu⟩ := hn
      exact Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)
  simp_rw [factor]
  rw [Finset.sum_comm]
  unfold partition
  refine Finset.sum_congr rfl fun choice _ => ?_
  by_cases h : ∃ v, centre toward accept choice v
  · obtain ⟨v, hv, uniq⟩ := (uniqueOwner choice).mp h
    rw [ite_eq_left h, Finset.sum_eq_single v]
    · exact (ite_eq_left hv).symm
    · intro u _ ne
      exact ite_eq_right fun ho => ne (uniq u ho)
    · simp
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro v _
    exact ite_eq_right fun ho => h ⟨v, ho.1⟩

theorem directed_message_factor {V : Type*} [Fintype V] [DecidableEq V] {C : V → Type*}
    [∀ u, Fintype (C u)] (toward : V → V → V)
    (accept : (u : V) → C u → V → Prop) (w : Sigma C → ℚ)
    (input target : V) (children : Finset V) (side : V → Finset V)
    (disjoint : ∀ i ∈ children, ∀ j ∈ children, i ≠ j → Disjoint (side i) (side j))
    (freeInput : ∀ i ∈ children, input ∉ side i)
    (_nextPort : toward input target = target)
    (sidePorts : ∀ i ∈ children, ∀ u ∈ side i, toward u target = toward u input) :
    entryMessage toward accept w (insert input (children.biUnion side)) target =
      localMass (fun u c => accept u c (toward u target)) w input *
        ∏ i ∈ children, entryMessage toward accept w (side i) input := by
  have notMember : input ∉ children.biUnion side := by
    simpa only [Finset.mem_biUnion, not_exists, not_and] using freeInput
  rw [entryMessage, Finset.prod_insert notMember, Finset.prod_biUnion disjoint]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  unfold entryMessage
  refine Finset.prod_congr rfl fun u hu => ?_
  unfold localMass
  exact Finset.sum_congr rfl fun c _ => by simp only [sidePorts i hi u hu]

theorem template_marginal_finite_derivative {V : Type*} [Fintype V] {C : V → Type*}
    [Fintype ((u : V) → C u)] (toward : V → V → V)
    (accept : (u : V) → C u → V → Prop) (w : Sigma C → ℚ) (v : V) (entry : C v) :
    templateMass toward accept w v entry =
      w ⟨v, entry⟩ *
        (partition toward accept (fun k => w k + if k = (⟨v, entry⟩ : Sigma C) then 1 else 0)
          - partition toward accept w) := by
  classical
  let varied (k : Sigma C) := w k + if k = (⟨v, entry⟩ : Sigma C) then 1 else 0
  let rest (choice : (u : V) → C u) :=
    ∏ u ∈ (Finset.univ : Finset V).erase v, w ⟨u, choice u⟩
  have changed (choice : (u : V) → C u) :
      mass varied choice = (w ⟨v, choice v⟩ + if choice v = entry then 1 else 0) * rest choice := by
    rw [mass, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
    unfold rest varied
    congr 1
    · simp
    · apply Finset.prod_congr rfl
      intro u hu
      have ne : (⟨u, choice u⟩ : Sigma C) ≠ ⟨v, entry⟩ :=
        fun eq => (Finset.mem_erase.mp hu).1 (congrArg Sigma.fst eq)
      simp [ne]
  have original (choice : (u : V) → C u) :
      mass w choice = w ⟨v, choice v⟩ * rest choice := by
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm
  change templateMass toward accept w v entry =
    w ⟨v, entry⟩ * (partition toward accept varied - partition toward accept w)
  rw [templateMass, partition, partition, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun choice _ => ?_
  by_cases feasible : ∃ u, centre toward accept choice u
  · by_cases eq : choice v = entry
    · simp only [feasible, eq, true_and, ite_true, changed, original]
      ring
    · simp only [feasible, eq, and_false, ite_false, ite_true, changed, original, add_zero,
        sub_self, mul_zero]
  · simp [feasible]

theorem majority_filters_intersect {V I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (subtree : I → Set V) (highest : I → V) (depth : V → ℕ)
    (sample : J → V) (w : J → ℚ) (nonnegative : ∀ j, 0 ≤ w j)
    (_positive : 0 < ∑ j, w j)
    (_highestMem : ∀ i, highest i ∈ subtree i)
    (pathLaw : ∀ i j x, x ∈ subtree i → x ∈ subtree j →
      depth (highest i) ≤ depth (highest j) → highest j ∈ subtree i)
    (strictMajority : ∀ i, (∑ j, w j) / 2 < ∑ j, if sample j ∈ subtree i then w j else 0) :
    ∃ r, ∀ i, r ∈ subtree i := by
  classical
  have pair (i k : I) : ∃ x, x ∈ subtree i ∧ x ∈ subtree k := by
    by_contra no
    have atMost (j : J) :
        (if sample j ∈ subtree i then w j else 0) +
          (if sample j ∈ subtree k then w j else 0) ≤ w j := by
      by_cases hi : sample j ∈ subtree i <;> by_cases hk : sample j ∈ subtree k
      · exact (no ⟨sample j, hi, hk⟩).elim
      · simp [hi, hk]
      · simp [hi, hk]
      · simpa [hi, hk] using nonnegative j
    have bound := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => atMost j)
    rw [Finset.sum_add_distrib] at bound
    linarith [strictMajority i, strictMajority k]
  obtain ⟨k, _, deepest⟩ :=
    Finset.exists_max_image (Finset.univ : Finset I) (fun i => depth (highest i)) Finset.univ_nonempty
  refine ⟨highest k, fun i => ?_⟩
  obtain ⟨x, hi, hk⟩ := pair i k
  exact pathLaw i k x hi hk (deepest i (Finset.mem_univ i))

theorem nested_level_two_counts :
    (∑ x : Fin 3, ∑ y : Fin 3,
      if witnessAllowed x y then witnessWeight x * witnessWeight y else 0) = 84 ∧
    (∑ y : Fin 3, if witnessAllowed 0 y then witnessWeight 0 * witnessWeight y else 0) = 24 ∧
    ¬ witnessAllowed 0 0 := by
  norm_num [Fin.sum_univ_succ, witnessAllowed, witnessWeight]

end BlobSupport
