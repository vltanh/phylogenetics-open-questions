module

public import CappedRF.Cube

@[expose] public noncomputable section

namespace CappedRF

open scoped Classical BigOperators

private theorem partial_mem_cherry {d : ℕ} (j : Fin d) (b : Bool) (x : PartialAssignment d) :
    cherry j b ∈ partialCube x ↔ x j = some b := by
  simp only [partialCube, Finset.mem_union, cherry_not_backbone, false_or, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, cherry_eq_iff]
  constructor
  · rintro ⟨⟨k, v⟩, hv, ⟨rfl, rfl⟩⟩
    exact hv
  · intro h
    exact ⟨(j,b), h, rfl, rfl⟩

theorem partialCube_complete {d : ℕ} (x : Assignment d) :
    partialCube (some ∘ x) = cube x := by
  ext S
  simp only [partialCube, cube, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.comp_apply, Option.some.injEq]
  apply or_congr_right
  constructor
  · rintro ⟨⟨j, b⟩, hb, hS⟩
    change x j = b at hb
    exact ⟨j, by rw [hb]; exact hS⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(j, x j), rfl, rfl⟩

private theorem left_difference {d : ℕ} (a : Assignment d) (x : PartialAssignment d) :
    partialCube x \ cube a =
      ((Finset.univ.filter fun p : Fin d × Bool => x p.1 = some p.2 ∧ a p.1 ≠ p.2).image
        fun p => cherry p.1 p.2) := by
  ext S
  constructor
  · intro h
    obtain ⟨hx, ha⟩ := Finset.mem_sdiff.mp h
    rcases Finset.mem_union.mp hx with hb | hv
    · exact (ha (Finset.mem_union_left _ hb)).elim
    · obtain ⟨⟨j,b⟩, hj, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨(j,b), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2, mt (cube_mem_cherry j b a).mpr ha⟩, rfl⟩
  · intro h
    obtain ⟨⟨j,b⟩, hj, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hx, ha⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_sdiff.mpr ⟨(partial_mem_cherry j b x).mpr hx, mt (cube_mem_cherry j b a).mp ha⟩

private theorem right_difference {d : ℕ} (a : Assignment d) (x : PartialAssignment d) :
    cube a \ partialCube x =
      ((Finset.univ.filter fun j => x j ≠ some (a j)).image fun j => cherry j (a j)) := by
  ext S
  constructor
  · intro h
    obtain ⟨ha, hx⟩ := Finset.mem_sdiff.mp h
    rcases Finset.mem_union.mp ha with hb | hv
    · exact (hx (Finset.mem_union_left _ hb)).elim
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, mt (partial_mem_cherry j (a j) x).mpr hx⟩, rfl⟩
  · intro h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_sdiff.mpr ⟨(cube_mem_cherry j (a j) a).mpr rfl,
      mt (partial_mem_cherry j (a j) x).mp (Finset.mem_filter.mp hj).2⟩

theorem partialCubeDistance {d : ℕ} (a : Assignment d) (x : PartialAssignment d) :
    rf (partialCube x) (cube a) = partialDistance a x := by
  have inj : Function.Injective (fun p : Fin d × Bool => cherry p.1 p.2) := by
    intro j k e
    exact Prod.ext ((cherry_eq_iff j.1 k.1 j.2 k.2).mp e).1
      ((cherry_eq_iff j.1 k.1 j.2 k.2).mp e).2
  have inj' : Function.Injective (fun j => cherry j (a j)) := by
    intro j k e
    exact ((cherry_eq_iff j k (a j) (a k)).mp e).1
  rw [rf, left_difference, right_difference, Finset.card_image_of_injective _ inj,
    Finset.card_image_of_injective _ inj', partialDistance]
  have card_eq {α : Type} (S : Finset α) : (S.card : ℤ) = ∑ _ ∈ S, (1 : ℤ) := by simp
  rw [card_eq, card_eq]
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases x j with
  | none => simp [coordinateCost]
  | some b => cases b <;> cases a j <;> simp [coordinateCost]

private theorem clipped_average {C l r v : ℝ} (h : l + r = 2*v) :
    min C l + min C r ≤ 2 * min C v := by
  rcases le_total C v with hcv | hvc
  · rw [min_eq_left hcv]
    linarith [min_le_left C l, min_le_left C r]
  · rw [min_eq_right hvc]
    linarith [min_le_right C l, min_le_right C r]

private theorem split_coordinate {d : ℕ} (a : Assignment d) (y : PartialAssignment d)
    (j : Fin d) (hj : y j = none) :
    partialDistance a (Function.update y j (some false)) +
      partialDistance a (Function.update y j (some true)) = 2 * partialDistance a y := by
  simp only [partialDistance, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases e : k = j
  · subst k
    cases a j <;> simp [Function.update_self, coordinateCost, hj]
  · simp [Function.update_of_ne e, two_mul]

private theorem missing_decreases {d : ℕ} (y : PartialAssignment d)
    (j : Fin d) (hj : y j = none) (b : Bool) :
    (Finset.univ.filter fun i => Function.update y j (some b) i = none).card <
      (Finset.univ.filter fun i => y i = none).card := by
  have e : (Finset.univ.filter fun i => Function.update y j (some b) i = none) =
      (Finset.univ.filter fun i => y i = none).erase j := by
    ext i
    by_cases hi : i = j
    · subst i
      simp
    · simp [hi]
  rw [e]
  exact Finset.card_erase_lt_of_mem (by simp [hj])

theorem roundPartial {m d : ℕ} (A : Fin m → Assignment d)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (C : ℝ) (y : PartialAssignment d) :
    ∃ x : Assignment d, partialLoss A w C (some ∘ x) ≤ partialLoss A w C y := by
  classical
  let measure : PartialAssignment d → ℕ := fun z => (Finset.univ.filter fun i => z i = none).card
  induction hc : measure y using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    by_cases hfull : ∀ i, (y i).isSome
    · let x : Assignment d := fun i => (y i).get (hfull i)
      have hx : (some ∘ x) = y := by
        funext i
        exact Option.some_get (hfull i)
      exact ⟨x, by rw [hx]⟩
    · push Not at hfull
      obtain ⟨j, hj⟩ := hfull
      have hnone : y j = none := by cases h : y j <;> simp_all
      let lo := Function.update y j (some false)
      let hi := Function.update y j (some true)
      have havg : partialLoss A w C lo + partialLoss A w C hi ≤ 2 * partialLoss A w C y := by
        simp only [partialLoss, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have hmid := clipped_average (C := C)
          (l := partialDistance (A i) lo) (r := partialDistance (A i) hi)
          (v := partialDistance (A i) y) (by exact_mod_cast split_coordinate (A i) y j hnone)
        simpa only [mul_add, mul_left_comm (w i) 2] using mul_le_mul_of_nonneg_left hmid (hw i)
      have hstep : ∃ b, partialLoss A w C (Function.update y j (some b)) ≤ partialLoss A w C y := by
        by_cases h : partialLoss A w C lo ≤ partialLoss A w C y
        · exact ⟨false, h⟩
        · exact ⟨true, by dsimp [lo, hi] at h havg ⊢; linarith⟩
      obtain ⟨b, hb⟩ := hstep
      let z := Function.update y j (some b)
      have hz : measure z < n := hc ▸ missing_decreases y j hnone b
      obtain ⟨x, hx⟩ := ih (measure z) hz z rfl
      exact ⟨x, hx.trans hb⟩

private def project {d : ℕ} (T : Family d) (j : Fin d) : Option Bool :=
  if cherry j true ∈ T then some true else if cherry j false ∈ T then some false else none

private theorem project_spec {d : ℕ} (T : Family d) (hT : Hierarchy T)
    (j : Fin d) (b : Bool) : project T j = some b ↔ cherry j b ∈ T := by
  cases b
  · by_cases ht : cherry j true ∈ T
    · simp [project, ht, cherries_exclusive hT j ht]
    · by_cases hf : cherry j false ∈ T <;> simp [project, ht, hf]
  · by_cases ht : cherry j true ∈ T <;> simp [project, ht]

private theorem projection_improves {d : ℕ} (T : Family d) (hT : Hierarchy T) (a : Assignment d) :
    rf (partialCube (project T)) (cube a) ≤ rf T (cube a) := by
  have left_sub : partialCube (project T) \ cube a ⊆ T \ cube a := by
    intro S h
    obtain ⟨hS, ha⟩ := Finset.mem_sdiff.mp h
    rcases Finset.mem_union.mp hS with hb | hv
    · exact (ha (Finset.mem_union_left _ hb)).elim
    · obtain ⟨⟨j,b⟩, hj, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_sdiff.mpr ⟨(project_spec T hT j b).mp (Finset.mem_filter.mp hj).2, ha⟩
  have right_sub : cube a \ partialCube (project T) ⊆ cube a \ T := by
    intro S h
    obtain ⟨ha, hS⟩ := Finset.mem_sdiff.mp h
    refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
    intro ht
    rcases Finset.mem_union.mp ha with hb | hv
    · exact hS (Finset.mem_union_left _ hb)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact hS ((partial_mem_cherry j (a j) (project T)).mpr ((project_spec T hT j (a j)).mpr ht))
  unfold rf
  exact add_le_add (by exact_mod_cast Finset.card_le_card left_sub)
    (by exact_mod_cast Finset.card_le_card right_sub)

private theorem partialLoss_eq {m d : ℕ} (A : Fin m → Assignment d) (w : Fin m → ℝ)
    (C : ℝ) (y : PartialAssignment d) :
    partialLoss A w C y = weightedLoss (fun i => cube (A i)) w C (partialCube y) := by
  simp only [partialLoss, weightedLoss, partialCubeDistance]

theorem roundDecision {m d : ℕ} (A : Fin m → Assignment d)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (C : ℝ) (T : Family d) (hT : Hierarchy T) :
    ∃ x : Assignment d, weightedLoss (fun i => cube (A i)) w C (cube x) ≤
      weightedLoss (fun i => cube (A i)) w C T := by
  obtain ⟨x, hx⟩ := roundPartial A w hw C (project T)
  refine ⟨x, ?_⟩
  rw [partialLoss_eq, partialLoss_eq, partialCube_complete] at hx
  refine hx.trans (Finset.sum_le_sum ?_)
  intro i _
  exact mul_le_mul_of_nonneg_left
    (min_le_min_left C (by exact_mod_cast projection_improves T hT (A i))) (hw i)

end CappedRF
