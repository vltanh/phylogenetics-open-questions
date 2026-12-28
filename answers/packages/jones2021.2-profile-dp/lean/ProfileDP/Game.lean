import ProfileDP.Extrema

namespace ProfileDP
noncomputable section

open scoped Classical

theorem parsimony_game {X I J Q : Type*} [Fintype X] [Fintype I] [Fintype J]
    [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (E : Finset ((X ⊕ I) × (X ⊕ I)))
    (F : Finset ((X ⊕ J) × (X ⊕ J))) :
    scoreGame (Q := Q) E F = directedParsimony (Q := Q) E F := by
  exact max_min_identity (fun χ a => cutScore E (Sum.elim χ a))
    (fun χ b => cutScore F (Sum.elim χ b))

theorem parsimony_orientations {X I J Q : Type*} [Fintype X] [Fintype I] [Fintype J]
    [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (E : Finset ((X ⊕ I) × (X ⊕ I)))
    (F : Finset ((X ⊕ J) × (X ⊕ J))) :
    parsimonyDistance (Q := Q) E F =
      max (scoreGame (Q := Q) E F) (scoreGame (Q := Q) F E) := by
  rw [parsimony_game, parsimony_game]
  unfold parsimonyDistance directedParsimony
  rw [high_abs]
  congr 2
  funext χ
  ring

theorem cut_sensitivity {V Q : Type*} [DecidableEq V] [DecidableEq Q]
    (E : Finset (V × V)) (B : Finset V) (c d : V → Q)
    (hoff : ∀ v, v ∉ B → c v = d v) :
    cutScore E c ≤ cutScore E d + boundaryBudget E B := by
  unfold cutScore boundaryBudget
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  by_cases ht : e.1 ∈ B ∨ e.2 ∈ B
  · simp only [if_pos ht]
    split_ifs <;> norm_num
  · have hu : e.1 ∉ B := fun h => ht (Or.inl h)
    have hv : e.2 ∉ B := fun h => ht (Or.inr h)
    simp [ht, hoff e.1 hu, hoff e.2 hv]

theorem budget_le_degree_sum {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (B : Finset V) :
    boundaryBudget E B ≤ ∑ v ∈ B, incidentDegree E v := by
  unfold boundaryBudget incidentDegree
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e he
  by_cases ht : e.1 ∈ B ∨ e.2 ∈ B
  · simp only [if_pos ht]
    rcases ht with hu | hv
    · calc
        (1 : ℤ) = (if e.1 = e.1 ∨ e.2 = e.1 then 1 else 0) := by simp
        _ ≤ ∑ v ∈ B, if e.1 = v ∨ e.2 = v then (1 : ℤ) else 0 := by
          exact Finset.single_le_sum (f := fun v => if e.1 = v ∨ e.2 = v then (1 : ℤ) else 0)
            (fun v hv => by split_ifs <;> norm_num) hu
    · calc
        (1 : ℤ) = (if e.1 = e.2 ∨ e.2 = e.2 then 1 else 0) := by simp
        _ ≤ ∑ v ∈ B, if e.1 = v ∨ e.2 = v then (1 : ℤ) else 0 := by
          exact Finset.single_le_sum (f := fun v => if e.1 = v ∨ e.2 = v then (1 : ℤ) else 0)
            (fun v hv => by split_ifs <;> norm_num) hv
  · simp only [if_neg ht]
    exact Finset.sum_nonneg (fun v hv => by split_ifs <;> norm_num)

theorem boundary_budget_bound {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (B : Finset V) (D : ℤ)
    (hdegree : ∀ v ∈ B, incidentDegree E v ≤ D) :
    boundaryBudget E B ≤ D * B.card := by
  calc
    boundaryBudget E B ≤ ∑ v ∈ B, incidentDegree E v := budget_le_degree_sum E B
    _ ≤ ∑ _v ∈ B, D := Finset.sum_le_sum hdegree
    _ = D * B.card := by simp [mul_comm]

theorem recolor_off {V Q : Type*} [DecidableEq V] (B : Finset V)
    (b : {v // v ∈ B} → Q) (c : V → Q) (v : V) (hv : v ∉ B) :
    recolor B b c v = c v := by
  simp [recolor, hv]

theorem graph_response_span {V Q Z : Type*} [DecidableEq V] [DecidableEq Q]
    [Fintype Z] [Nonempty Z] (E : Finset (V × V)) (B : Finset V)
    (inside : Z → V → Q) (offset : ℤ) (x y : {v // v ∈ B} → Q) :
    graphResponse E B inside offset x ≤ graphResponse E B inside offset y +
      boundaryBudget E B := by
  obtain ⟨z, hz⟩ := low_attained (fun z => cutScore E (recolor B y (inside z)))
  have hlo := low_le (fun z => cutScore E (recolor B x (inside z))) z
  have hs := cut_sensitivity E B (recolor B x (inside z)) (recolor B y (inside z))
    (fun v hv => by simp [recolor, hv])
  unfold graphResponse
  omega

theorem graph_normalized_bound {V Q Z : Type*} [Fintype V] [DecidableEq V]
    [Fintype Q] [Nonempty Q] [DecidableEq Q] [Fintype Z] [Nonempty Z]
    (E : Finset (V × V)) (B : Finset V) (inside : Z → V → Q)
    (offset D : ℤ) (hdegree : ∀ v ∈ B, incidentDegree E v ≤ D) :
    ∀ b, 0 ≤ normalized (graphResponse E B inside offset) b ∧
      normalized (graphResponse E B inside offset) b ≤ D * B.card := by
  intro b
  constructor
  · exact normalize_nonneg _ b
  · apply normalize_span _ (D * B.card) _ b
    intro x y
    exact (graph_response_span E B inside offset x y).trans
      (add_le_add_right (boundary_budget_bound E B D hdegree) _)

/-- The explicit scalar bridge used with the cited 3-approximate TBR upper
certificate and Jones--Kelk--Stougie's 1120k bound. It is not a new claim
about the existence of those published certificates. -/
theorem parameter_bridge (k t K : ℕ) (hkt : k ≤ t) (htK : t ≤ K)
    (happrox : K ≤ 3 * t) (hstruct : t ≤ 1120 * k) :
    2 * k ≤ 2 * K ∧ 2 * K ≤ 6720 * k := by
  constructor
  · omega
  · omega

end
end ProfileDP
