module

public import ReconciliationUncertainty.GenDefs

@[expose] public noncomputable section

namespace ReconciliationUncertainty

open ReconciliationUncertainty.Tree Finset

theorem event_totals_cost {β : Type} [DecidableEq β] (S G : Tree β)
    (stem : Bool) (d l : ℝ) :
    directCost S G stem d l =
      d * (duplicationTotal S G : ℝ) + l * (lossTotal S G stem : ℝ) := by
  unfold directCost duplicationTotal lossTotal
  generalize localSplits G = xs
  induction xs with
  | nil => cases stem <;> simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, add_assoc, Nat.cast_add, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero] at ih ⊢
    linarith

theorem pgf_singleton {α β : Type} [DecidableEq β] (σ : α → β) (S : Tree β)
    (x : α) (z w : ℝ) :
    eventPGF σ S [(1, leaf x)] false z w = 1 := by
  simp [eventPGF, avg, project, duplicationTotal, lossTotal, localSplits]

private lemma projectedSupport {α β : Type} [DecidableEq α] [DecidableEq β]
    (σ : α → β) (G : Tree α) : support (project σ G) = (support G).image σ := by
  induction G with
  | leaf x => simp [project, support, leaves]
  | node a b ha hb =>
    simp only [project, support, leaves, List.toFinset_append, image_union] at ha hb ⊢
    rw [ha, hb]

theorem pgf_stem {α β : Type} [DecidableEq α] [DecidableEq β] (σ : α → β)
    (S : Tree β) (P : Law α) (C : Finset α) (full : ∀ p ∈ P, support p.2 = C)
    (z w : ℝ) :
    eventPGF σ S P true z w =
      w ^ mappedDepth S (C.image σ) * eventPGF σ S P false z w := by
  unfold eventPGF avg
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  simp only [lossTotal, projectedSupport, full p hp, ite_true, Bool.false_eq_true,
    ite_false, add_zero, pow_add]
  ring

private lemma joinAvg {α : Type} (P Q : Law α) (f : Tree α → ℝ) (b : ℝ)
    (eq : ∀ p ∈ P, ∀ q ∈ Q, f (node p.2 q.2) = b * f p.2 * f q.2) :
    avg (independentJoin P Q) f = b * avg P f * avg Q f := by
  induction P with
  | nil => simp [independentJoin, avg]
  | cons p ps ih =>
    have rest := ih fun r hr => eq r (List.mem_cons_of_mem p hr)
    have first : avg (Q.map fun q => (p.1 * q.1, node p.2 q.2)) f =
        (b * (p.1 * f p.2)) * avg Q f := by
      unfold avg
      rw [List.map_map, ← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro q hq
      simp only [Function.comp_apply, eq p List.mem_cons_self q hq]
      ring
    simp only [avg, independentJoin, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons] at first rest ⊢
    rw [first, rest]
    ring

theorem pgf_join {α β : Type} [DecidableEq α] [DecidableEq β] (σ : α → β)
    (S : Tree β) (P Q : Law α) (A B : Finset α)
    (left : ∀ p ∈ P, support p.2 = A) (right : ∀ q ∈ Q, support q.2 = B)
    (z w : ℝ) :
    eventPGF σ S (independentJoin P Q) false z w =
      z ^ (if localDup S (A.image σ) (B.image σ) then 1 else 0 : ℕ) *
      w ^ localLoss S (A.image σ) (B.image σ) *
      eventPGF σ S P false z w * eventPGF σ S Q false z w := by
  unfold eventPGF
  apply joinAvg
  intro p hp q hq
  simp only [duplicationTotal, lossTotal, project, localSplits, List.map_append,
    List.sum_append, List.map_cons, List.sum_cons, projectedSupport,
    left p hp, right q hq, Bool.false_eq_true, ite_false, add_zero, pow_add]
  ring

private lemma mixtureAvg {α ι : Type} [DecidableEq ι] (s : Finset ι)
    (r : ι → ℝ) (law : ι → Law α) (f : Tree α → ℝ) :
    avg (s.toList.flatMap fun i => (law i).map fun p => (r i * p.1, p.2)) f =
      ∑ i ∈ s, r i * avg (law i) f := by
  have eq := List.sum_toFinset (fun i => r i * avg (law i) f) s.nodup_toList
  rw [Finset.toList_toFinset] at eq
  rw [eq]
  generalize s.toList = xs
  induction xs with
  | nil => simp [avg]
  | cons i xs ih =>
    simp only [avg, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, List.map_map, ← List.sum_map_mul_left]
    simp only [Function.comp_def, mul_assoc]

theorem pgf_expansion {α β : Type} [DecidableEq α] [DecidableEq β] (σ : α → β)
    (S : Tree β) (P : Law α) (C : Finset α) (lefts : Finset (Finset α))
    (child : Finset α → Law α) (full : ∀ A, ∀ p ∈ child A, support p.2 = A)
    (z w : ℝ) :
    eventPGF σ S (splitExpansion P C lefts child) false z w =
      ∑ A ∈ lefts, branchProbability P A (C \ A) *
        z ^ (if localDup S (A.image σ) ((C \ A).image σ) then 1 else 0 : ℕ) *
        w ^ localLoss S (A.image σ) ((C \ A).image σ) *
        eventPGF σ S (child A) false z w * eventPGF σ S (child (C \ A)) false z w := by
  unfold splitExpansion
  rw [eventPGF, mixtureAvg lefts (fun A => branchProbability P A (C \ A))
    (fun A => independentJoin (child A) (child (C \ A)))]
  apply sum_congr rfl
  intro A _
  have h := pgf_join σ S _ _ A (C \ A) (full A) (full (C \ A)) z w
  unfold eventPGF at h ⊢
  rw [h]
  ring

end ReconciliationUncertainty
