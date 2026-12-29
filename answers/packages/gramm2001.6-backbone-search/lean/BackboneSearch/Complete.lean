module
public import BackboneSearch.Private
@[expose] public section
namespace BackboneSearch

/-- Agreement on all observations involving at least three backbone anchors. -/
def Agrees (c d : Costs) := ∀ q, 3 ≤ (q ∩ Finset.range 4).card → ∀ s, c q s = d q s

theorem agreed_retained {c d : Costs} (agree : Agrees c d) (B : BTree)
    (hB : B ∈ initial) (T : BTree) : retained B T c = retained B T d := by
  unfold retained
  apply Finset.sum_congr rfl
  intro q hq
  apply agree
  simpa only [(initial_spec B hB).2] using (Finset.mem_filter.mp hq).2

theorem agreed_bound {c d : Costs} (agree : Agrees c d) (B : BTree)
    (hB : B ∈ initial) (xs : List Nat) : bound c B xs = bound d B xs := by
  have internalEq : internal c B = internal d B := by
    unfold internal
    apply Finset.sum_congr rfl
    intro q hq
    have h := Finset.mem_powersetCard.mp hq
    apply agree
    have inter : q ∩ Finset.range 4 = q := by
      apply Finset.inter_eq_left.mpr
      simpa only [(initial_spec B hB).2] using h.1
    rw [inter, h.2]
    omega
  have placeEq (x : Nat) (p : List Bool) : placementCost c B x p = placementCost d B x p := by
    unfold placementCost
    apply Finset.sum_congr rfl
    intro s hs
    have h := Finset.mem_powersetCard.mp hs
    apply agree
    have subset : s ⊆ insert x s ∩ Finset.range 4 := by
      intro a ha
      exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem ha,
        by simpa only [(initial_spec B hB).2] using h.1 ha⟩
    simpa only [h.2] using Finset.card_le_card subset
  have fe (x : Nat) : placementCost c B x = placementCost d B x := funext (placeEq x)
  simp only [bound, internalEq, fe]

def completedPrefer (T : BTree) (q : Finset Nat) : Fin 3 :=
  if 3 ≤ (q ∩ Finset.range 4).card then basePrefer q else code T q

def completedCost (T : BTree) : Costs := fun q s => if s = completedPrefer T q then 0 else 1

theorem completed_agrees (T : BTree) : Agrees (completedCost T) baseCost := by
  intro q hq s
  simp [completedCost, completedPrefer, hq, baseCost]

theorem completed_unit (T : BTree) : ∀ q s, completedCost T q s ≤ 1 := by
  intro q s
  unfold completedCost
  split <;> omega

theorem completed_internal (T B : BTree) (hB : B ∈ initial) :
    internal (completedCost T) T = retained B T baseCost := by
  simp only [internal, retained, (initial_spec B hB).2, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases h : 3 ≤ (q ∩ Finset.range 4).card
  · simp [completedCost, completedPrefer, h, baseCost]
  · simp [completedCost, completedPrefer, h]

theorem outside_ge {t x : Nat} (hx : x ∈ outside t) : 4 ≤ x := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  omega

theorem base_min_lower (x : Nat) (hx : 4 ≤ x) (B : BTree) (hB : B ∈ initial) :
    2 ≤ listMin ((sites B).map (placementCost baseCost B x)) := by
  obtain ⟨p, hp, heq⟩ := placement_min_attained baseCost B x
  rw [← heq]
  exact base_placement_lower x hx B hB p hp

theorem base_min_first (x : Nat) (hx : 4 ≤ x) :
    listMin ((sites firstBase).map (placementCost baseCost firstBase x)) = 2 := by
  apply Nat.le_antisymm
  · have h := placement_min_le baseCost firstBase x [] (nil_mem_sites firstBase)
    rwa [base_placement_attains x hx] at h
  · exact base_min_lower x hx firstBase firstBase_initial

theorem base_bound_lower (t : Nat) (B : BTree) (hB : B ∈ initial) :
    2*t ≤ bound baseCost B (outside t) := by
  have h := sum_map_le_of_mem (outside t) (fun _ => 2)
    (fun x => listMin ((sites B).map (placementCost baseCost B x)))
    (fun x hx => base_min_lower x (outside_ge hx) B hB)
  rw [List.map_const', List.sum_replicate_nat, outside_length] at h
  unfold bound
  omega

theorem base_bound_first (t : Nat) : bound baseCost firstBase (outside t) = 2*t := by
  have mapeq : (outside t).map
      (fun x => listMin ((sites firstBase).map (placementCost baseCost firstBase x))) =
      (outside t).map (fun _ => 2) := by
    apply List.map_congr_left
    intro x hx
    exact base_min_first x (outside_ge hx)
  simp only [bound, firstBase_internal, mapeq, List.map_const', List.sum_replicate_nat,
    outside_length, Nat.zero_add]
  omega

theorem look_initial_three (t : Nat) (pos : 0 < t) (c : Costs)
    (agree : Agrees c baseCost) :
    (initial.map (fun B => visit true c (2*t-1) B (outside t))).sum = 3 := by
  have prune (B : BTree) (hB : B ∈ initial) : visit true c (2*t-1) B (outside t) = 1 := by
    have lb : 2*t ≤ bound c B (outside t) := by
      rw [agreed_bound agree B hB]
      exact base_bound_lower t B hB
    have nonempty : outside t ≠ [] := by
      intro h
      have hh := congrArg List.length h
      rw [outside_length] at hh
      simp only [List.length_nil] at hh
      omega
    cases hs : outside t with
    | nil => contradiction
    | cons x xs =>
      rw [hs] at lb
      simp only [visit, Bool.true_eq, ite_true]
      rw [if_pos (by omega)]
  have mapeq : initial.map (fun B => visit true c (2*t-1) B (outside t)) =
      initial.map (fun _ => 1) := by
    apply List.map_congr_left
    exact prune
  rw [mapeq, List.map_const', List.sum_replicate_nat, initial_length]

/-- A complete quartet preference table extending the private radius-two words. -/
theorem complete_separation (t : Nat) (pos : 0 < t) :
    ∃ prefer : Finset Nat → Fin 3,
      let c : Costs := fun q s => if s = prefer q then 0 else 1
      (∀ B ∈ initial, ∀ T ∈ grow B (outside t), 2*t ≤ internal c T) ∧
      (∃ B ∈ initial, ∃ T ∈ grow B (outside t), internal c T = 2*t) ∧
      (initial.map (fun B => visit true c (2*t-1) B (outside t))).sum = 3 ∧
      ∀ r, 4 ≤ r → r ≤ t+4 → r.choose 4 ≤ 2*t-1 →
        prefixCount r ≤ (initial.map (fun B => visit false c (2*t-1) B (outside t))).sum := by
  obtain ⟨T, hT, costT⟩ := (projection_exact baseCost firstBase (outside t)
    (outside_proper t firstBase firstBase_initial)).2
  rw [base_bound_first] at costT
  refine ⟨completedPrefer T, ?_⟩
  change (∀ B ∈ initial, ∀ U ∈ grow B (outside t), 2*t ≤ internal (completedCost T) U) ∧ _
  refine ⟨?_, ?_, look_initial_three t pos (completedCost T) (completed_agrees T), ?_⟩
  · intro B hB U hU
    have low := ((projection_exact baseCost B (outside t) (outside_proper t B hB)).1 U hU)
    have sub : retained B U (completedCost T) ≤ internal (completedCost T) U := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (by intros; omega)
    rw [agreed_retained (completed_agrees T) B hB U] at sub
    exact (base_bound_lower t B hB).trans (low.trans sub)
  · refine ⟨firstBase, firstBase_initial, T, hT, ?_⟩
    change internal (completedCost T) T = 2*t
    rw [completed_internal T firstBase firstBase_initial]
    exact costT
  · intro r hr hrt hk
    exact baseline_initial_lower (completedCost T) (completed_unit T) t (2*t-1) r hr hrt hk

end BackboneSearch
