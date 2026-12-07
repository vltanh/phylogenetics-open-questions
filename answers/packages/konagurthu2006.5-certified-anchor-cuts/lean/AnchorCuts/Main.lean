module

public import AnchorCuts.Defs

public section

set_option autoImplicit false

namespace AnchorCuts

open scoped BigOperators

noncomputable section

theorem eraseProjectedReset (s oLeft oRight eLeft eRight : ℤ) (p q : PairMask)
    (hLeft : 0 ≤ oLeft) (hRight : 0 ≤ oRight) :
    pairCharge s oLeft oRight eLeft eRight p q ≤
      pairCharge s oLeft oRight eLeft eRight p (false, false) +
        pairCharge s oLeft oRight eLeft eRight (false, false) q := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
    simp [pairCharge] <;> omega

theorem eraseAllProjectedResets (oLeft oRight eLeft eRight : ℤ)
    (hLeft : 0 ≤ oLeft) (hRight : 0 ≤ oRight)
    (columns : List (PairMask × ℤ)) (previous : PairMask) :
    pairPathCost oLeft oRight eLeft eRight previous
      (columns.filter (fun column => decide (column.1 ≠ (false, false)))) ≤
      pairPathCost oLeft oRight eLeft eRight previous columns := by
  induction columns generalizing previous with
  | nil => simp [pairPathCost]
  | cons column columns ih =>
    rcases column with ⟨current, substitution⟩
    by_cases reset : current = (false, false)
    · subst current
      have removeOne :
          pairPathCost oLeft oRight eLeft eRight previous columns ≤
            pairPathCost oLeft oRight eLeft eRight previous
              (((false, false), substitution) :: columns) := by
        cases columns with
        | nil => simp [pairPathCost, pairCharge]
        | cons next rest =>
          rcases next with ⟨mask, score⟩
          have h := eraseProjectedReset score oLeft oRight eLeft eRight previous mask hLeft hRight
          simp only [pairPathCost]
          simp only [pairCharge, Bool.false_eq_true, Prod.mk.injEq, and_false, ite_false, and_self] at *
          omega
      simpa using (ih previous).trans removeOne
    · simpa [List.filter_cons, reset, pairPathCost] using
        add_le_add_left (ih current)
          (pairCharge substitution oLeft oRight eLeft eRight previous current)

theorem conditionedPairSum {n : ℕ} {G : Type*} [DecidableEq G]
    (opt avoid require native : Costs n) (group : Fin n → G)
    (h : ∀ ij ∈ pairs n, opt ij +
      (if group ij.1 = group ij.2 then require ij else avoid ij) ≤ native ij) :
    (pairs n).sum opt + partitionCost avoid require group Finset.univ ≤
      (pairs n).sum native := by
  simp only [partitionCost, Finset.mem_univ, and_self, ite_true, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum h

theorem cutLowerBoundsPartition {n : ℕ} {G : Type*} [DecidableEq G]
    (avoid require : Costs n) (group : Fin n → G) (bound : ℤ)
    (hAvoid : ∀ ij ∈ pairs n, 0 ≤ avoid ij)
    (hRequire : ∀ ij ∈ pairs n, 0 ≤ require ij)
    (hGroup : Nontrivial group) (hCut : CutLower avoid bound) :
    bound ≤ partitionCost avoid require group Finset.univ := by
  obtain ⟨i, j, hij⟩ := hGroup
  let side (t : Fin n) : Bool := decide (group t = group i)
  have hSide : Nontrivial side := by
    refine ⟨i, j, ?_⟩
    simp [side, Ne.symm hij]
  refine (hCut side hSide).trans ?_
  simp only [partitionCost, Finset.mem_univ, and_self, ite_true]
  refine Finset.sum_le_sum fun ij hij' => ?_
  by_cases he : group ij.1 = group ij.2
  · have hs : side ij.1 = side ij.2 := by simp [side, he]
    simp [he, hs, hRequire ij hij']
  · by_cases hs : side ij.1 = side ij.2
    · simp [he, hs, hAvoid ij hij']
    · simp [he, hs]

theorem strictAnchorForcing {A : Type*} (cost : A → ℤ) (realizes : A → Prop)
    (opt incumbent : A) (pairBaseline outsideLoss : ℤ)
    (hOpt : cost opt ≤ cost incumbent)
    (hOutside : ∀ a, ¬ realizes a → pairBaseline + outsideLoss ≤ cost a)
    (hStrict : cost incumbent - pairBaseline < outsideLoss) : realizes opt := by
  by_contra h
  have hout := hOutside opt h
  omega

theorem partitionBlockRecurrence {n : ℕ} {G : Type*} [DecidableEq G]
    (avoid require : Costs n) (group : Fin n → G) (S T : Finset (Fin n))
    (hSubset : T ⊆ S)
    (hSame : ∀ i ∈ T, ∀ j ∈ T, group i = group j)
    (hDifferent : ∀ i ∈ T, ∀ j ∈ S \ T, group i ≠ group j) :
    partitionCost avoid require group S =
      internalCost require T + internalCost avoid S - internalCost avoid T -
        internalCost avoid (S \ T) + partitionCost avoid require group (S \ T) := by
  simp only [partitionCost, internalCost, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  by_cases hiT : ij.1 ∈ T
  · have hiS := hSubset hiT
    by_cases hjT : ij.2 ∈ T
    · have hjS := hSubset hjT
      simp [hiS, hjS, hiT, hjT, hSame _ hiT _ hjT]
    by_cases hjS : ij.2 ∈ S
    · have hne := hDifferent _ hiT _ (Finset.mem_sdiff.mpr ⟨hjS, hjT⟩)
      simp [hiS, hjS, hiT, hjT, hne]
    · simp [hiS, hjS, hiT, hjT]
  · by_cases hjT : ij.2 ∈ T
    · have hjS := hSubset hjT
      by_cases hiS : ij.1 ∈ S
      · have hne := hDifferent _ hjT _ (Finset.mem_sdiff.mpr ⟨hiS, hiT⟩)
        simp [hiS, hjS, hiT, hjT, Ne.symm hne]
      · simp [hiS, hjS, hiT, hjT]
    · by_cases hiS : ij.1 ∈ S <;> by_cases hjS : ij.2 ∈ S <;>
        simp [hiS, hjS, hiT, hjT]

theorem differentPartnerMinimum {L : Type*} [DecidableEq L] (cost : L → ℤ)
    (best second forbidden : L) (hne : best ≠ second)
    (hBest : ∀ label, cost best ≤ cost label)
    (hSecond : ∀ label, label ≠ best → cost second ≤ cost label) :
    IsLeast (cost '' {label : L | label ≠ forbidden})
      (if best = forbidden then cost second else cost best) := by
  by_cases hb : best = forbidden
  · subst forbidden
    simp only [ite_true]
    refine ⟨⟨second, hne.symm, rfl⟩, ?_⟩
    rintro x ⟨label, hlabel, heq⟩
    subst x
    exact hSecond label hlabel
  · simp only [ite_eq_right hb]
    refine ⟨⟨best, hb, rfl⟩, ?_⟩
    rintro x ⟨label, _, heq⟩
    subst x
    exact hBest label

theorem allRowAnchorScoreSplit {n : ℕ} (opening extension : Costs n)
    (left right : List (Column n)) (anchor : Column n)
    (hFull : ∀ i, anchor.active i = true) :
    pathCost opening extension (fun _ => false) (left ++ (anchor :: right)) =
      pathCost opening extension (fun _ => false) left +
      (pairs n).sum anchor.substitution + pathCost opening extension (fun _ => false) right := by
  have anchorCost (prev : Mask n) :
      columnCost opening extension prev anchor = (pairs n).sum anchor.substitution := by
    unfold columnCost
    exact Finset.sum_congr rfl fun ij _ => by simp [pairMask, hFull, pairCharge]
  have reset :
      pathCost opening extension anchor.active right =
        pathCost opening extension (fun _ => false) right := by
    cases right with
    | nil => rfl
    | cons c cs =>
      simp only [pathCost, add_right_cancel_iff, columnCost]
      refine Finset.sum_congr rfl fun ij _ => ?_
      cases hi : c.active ij.1 <;> cases hj : c.active ij.2 <;>
        simp [pairMask, hi, hj, hFull, pairCharge]
  have split (prev : Mask n) :
      pathCost opening extension prev (left ++ (anchor :: right)) =
        pathCost opening extension prev left + (pairs n).sum anchor.substitution +
          pathCost opening extension (fun _ => false) right := by
    induction left generalizing prev with
    | nil => simp [pathCost, anchorCost, reset]
    | cons c cs ih => simp [pathCost, ih, add_assoc]
  exact split _

theorem independentBlockOptima {X : Type*} [Fintype X] {A : X → Type*}
    (cost : ∀ i, A i → ℤ) (chosen : ∀ i, A i)
    (hMin : ∀ i a, cost i (chosen i) ≤ cost i a) :
    ∀ alternatives : ∀ i, A i,
      (∑ i, cost i (chosen i)) ≤ ∑ i, cost i (alternatives i) := by
  intro alternatives
  exact Finset.sum_le_sum fun i _ => hMin i (alternatives i)

theorem singletonStrictWitness :
    IsLeast {value : ℤ | ∃ group : Fin 4 → Bool, Nontrivial group ∧
      value = partitionCost singletonAvoid (fun _ => 0) group Finset.univ} 3 ∧
    IsLeast {value : ℤ | ∃ group : Fin 4 → Fin 4, Nontrivial group ∧
      value = partitionCost singletonAvoid singletonRequire group Finset.univ} 7 := by
  let cut (i : Fin 4) : Bool := i.val == 3
  let blocks (i : Fin 4) : Fin 4 := if i.val = 3 then 1 else 0
  have hcut : ∀ group : Fin 4 → Bool, Nontrivial group →
      3 ≤ partitionCost singletonAvoid (fun _ => 0) group Finset.univ := by decide +kernel
  have hblocks : ∀ group : Fin 4 → Fin 4, Nontrivial group →
      7 ≤ partitionCost singletonAvoid singletonRequire group Finset.univ := by decide +kernel
  refine ⟨⟨⟨cut, ⟨0, 3, by decide⟩, by decide⟩, ?_⟩,
    ⟨⟨blocks, ⟨0, 3, by decide⟩, by decide⟩, ?_⟩⟩
  · rintro _ ⟨group, hg, rfl⟩
    exact hcut group hg
  · rintro _ ⟨group, hg, rfl⟩
    exact hblocks group hg

end

end AnchorCuts
