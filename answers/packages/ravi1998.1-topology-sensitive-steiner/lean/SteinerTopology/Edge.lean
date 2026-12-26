import SteinerTopology.Main

namespace SteinerTopology.Tree

universe u v
variable {L : Type u} {X : Type v} [DecidableEq L] [PseudoMetricSpace X]
variable (ℓ : L → X) (M : Finset L → X)

@[simp] theorem edgeJoin_leaves (left right : Tree L X) :
    leaves (edgeJoin ℓ left right) = leaves left ∪ leaves right := by
  simp [edgeJoin, leaves, twoChildren, Finset.univ_fin2]

theorem edgeJoin_unique (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right)) : Unique (edgeJoin ℓ left right) := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [twoChildren] using hl
    · simpa [twoChildren] using hr
  · intro i j hne
    fin_cases i <;> fin_cases j
    · exact False.elim (hne rfl)
    · simpa [twoChildren] using hdis
    · simpa [twoChildren] using hdis.symm
    · exact False.elim (hne rfl)

theorem edgeJoin_degree (p : ℕ) (hp : 2 ≤ p) (left right : Tree L X)
    (hl : DegreeBound p left) (hr : DegreeBound p right) :
    DegreeBound p (edgeJoin ℓ left right) := by
  refine ⟨hp, ?_⟩
  intro i
  fin_cases i
  · simpa [twoChildren] using hl
  · simpa [twoChildren] using hr

/-- The original edge is retained; only the auxiliary root is discarded. -/
theorem edge_candidate_bound (p : ℕ) (hp : 2 ≤ p) (hM : MedianSpec p ℓ M)
    (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right))
    (hpl : DegreeBound p left) (hpr : DegreeBound p right) :
    ∃ A : Labeling left, ∃ B : Labeling right,
      Admissible (Candidate (leaves left ∪ leaves right) p ℓ M) ℓ left A ∧
      Admissible (Candidate (leaves left ∪ leaves right) p ℓ M) ℓ right B ∧
      edgeCost ℓ left right A B ≤
        dist (rootReference ℓ left) (rootReference ℓ right) +
          bound ℓ left 1 1 + bound ℓ right 1 1 := by
  rcases exists_candidate_bound ℓ M p hM (edgeJoin ℓ left right)
      (edgeJoin_unique ℓ left right hl hr hdis)
      (edgeJoin_degree ℓ p hp left right hpl hpr) with ⟨A, hA, hcost⟩
  have hleft : Admissible (Candidate (leaves left ∪ leaves right) p ℓ M)
      ℓ left (A.2 0) := by
    simpa only [edgeJoin_leaves, twoChildren, ite_eq_left rfl] using! hA.2 0
  have hright : Admissible (Candidate (leaves left ∪ leaves right) p ℓ M)
      ℓ right (A.2 1) := by
    simpa [twoChildren] using hA.2 1
  refine ⟨A.2 0, A.2 1, hleft, hright, ?_⟩
  have hcollapse := collapse_root_edge ℓ left right (A.2 0) (A.2 1) A.1
  simp only [edgeJoin, cost, bound, twoChildren] at hcost
  simp at hcost
  dsimp [edgeCost]
  linarith

/-- The exact source candidate objective on the original, unsplit edge. -/
theorem edge_algorithm_bound (p : ℕ) (hp : 2 ≤ p) (hM : MedianSpec p ℓ M)
    (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right))
    (hpl : DegreeBound p left) (hpr : DegreeBound p right) :
    edgeAlgorithmCost p ℓ M left right ≤
      dist (rootReference ℓ left) (rootReference ℓ right) +
        bound ℓ left 1 1 + bound ℓ right 1 1 := by
  rcases edge_candidate_bound ℓ M p hp hM left right hl hr hdis hpl hpr with
    ⟨A, B, hA, hB, hcost⟩
  have hle : edgeAlgorithmCost p ℓ M left right ≤ edgeCost ℓ left right A B := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨U, V, _, _, rfl⟩
      exact add_nonneg (add_nonneg (cost_nonneg ℓ left U) (cost_nonneg ℓ right V)) dist_nonneg
    · exact ⟨A, B, hA, hB, rfl⟩
  exact hle.trans hcost

/-- Full coefficient-ratio theorem for an arbitrary selected edge of a tree. -/
theorem edge_algorithm_ratio (p : ℕ) (hp : 2 ≤ p) (hM : MedianSpec p ℓ M)
    (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right))
    (hpl : DegreeBound p left) (hpr : DegreeBound p right)
    (R : ℝ) (hR : 1 ≤ R)
    (hcl : CoefficientCap left 1 1 R) (hcr : CoefficientCap right 1 1 R) :
    edgeAlgorithmCost p ℓ M left right ≤
      R * (referenceCost ℓ left + referenceCost ℓ right +
        dist (rootReference ℓ left) (rootReference ℓ right)) := by
  have hbase := edge_algorithm_bound ℓ M p hp hM left right hl hr hdis hpl hpr
  have hleft := bound_le_cap ℓ left 1 1 R hcl
  have hright := bound_le_cap ℓ right 1 1 R hcr
  have hedge := mul_le_mul_of_nonneg_right hR
    (show 0 ≤ dist (rootReference ℓ left) (rootReference ℓ right) from dist_nonneg)
  simp only [one_mul] at hedge
  nlinarith

omit [DecidableEq L] [PseudoMetricSpace X] in
theorem adaptiveFactor_lt_two (p : ℕ) (t : Tree L X) (a b : ℝ) (hb : b < 2) :
    adaptiveFactor p t a b < 2 := by
  induction t generalizing a b with
  | leaf i => norm_num [adaptiveFactor]
  | node x n kids ih =>
    have hq : adaptiveStep p n a b < 2 := by
      have hd : (0 : ℝ) < n + 2 := by positivity
      unfold adaptiveStep
      split_ifs with h
      · have ha := h.2
        have : (a + b) / (n + 2) < 1 := (div_lt_iff₀ hd).mpr (by linarith)
        linarith
      · have : ((n : ℝ) + b) / (n + 2) < 1 := (div_lt_iff₀ hd).mpr (by linarith)
        linarith
    rw [adaptiveFactor]
    refine max_lt hq ?_
    rw [Finset.sup'_lt_iff]
    exact fun i _ => ih i 1 _ hq

theorem adaptiveBound_le_factor (p : ℕ) (t : Tree L X) (a b : ℝ) :
    adaptiveBound p ℓ t a b ≤ adaptiveFactor p t a b * referenceCost ℓ t := by
  induction t generalizing a b with
  | leaf i => simp [adaptiveBound, adaptiveFactor]
  | node x n kids ih =>
    let q := adaptiveStep p n a b
    let R := adaptiveFactor p (.node x n kids) a b
    have hq : q ≤ R := by unfold R; rw [adaptiveFactor]; exact le_max_left ..
    have hi (i) : adaptiveFactor p (kids i) 1 q ≤ R := by
      unfold R
      rw [adaptiveFactor]
      exact le_trans (Finset.le_sup' (fun j => adaptiveFactor p (kids j) 1 q)
        (Finset.mem_univ i)) (le_max_right ..)
    rw [adaptiveBound, referenceCost_node, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [add_comm (referenceCost _ _), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hq dist_nonneg)
      ((ih i 1 q).trans (mul_le_mul_of_nonneg_right (hi i)
        (cost_nonneg ℓ (kids i) (referenceLabeling _))))

/-- Choosing the nearest representative saves both legs through O at its index. -/
theorem leaf_estimate (n : ℕ) (O : X) (o y r : Fin (n + 2) → X)
    (c : Fin (n + 2) → ℝ) (b : ℝ) (hb : 0 ≤ b) :
    ∃ j, (∑ i, (c i + dist (r j) (y i))) + b * dist O (r j) ≤
      ∑ i, ((1 + ((n : ℝ) + b) / (n + 2)) * dist O (o i) +
        (c i + dist (y i) (r i) +
          (1 + ((n : ℝ) + b) / (n + 2)) * dist (o i) (r i))) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun i => dist O (r i))
    Finset.univ_nonempty
  refine ⟨j, ?_⟩
  have hnear := Finset.sum_le_sum hj
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hnear
  push_cast at hnear
  have hcost : (∑ i, dist (r j) (y i)) ≤
      ∑ i, (dist (y i) (r i) + dist O (r i) + dist O (r j) -
        (if i = j then 2 * dist O (r j) else 0)) := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with h
    · subst i
      rw [dist_comm (r j) (y j)]
      linarith
    · have ht := dist_triangle (r j) O (r i)
      rw [dist_comm (r j) O] at ht
      have hu := dist_triangle (r j) (r i) (y i)
      rw [dist_comm (r i) (y i)] at hu
      linarith
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hcost
  push_cast at hcost
  have href : (∑ i, dist O (r i)) ≤
      (∑ i, dist O (o i)) + (∑ i, dist (o i) (r i)) := by
    simpa only [Finset.sum_add_distrib] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n + 2))))
        (fun i _ => dist_triangle O (o i) (r i)))
  have hq : 0 ≤ ((n : ℝ) + b) / (n + 2) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hnear hq
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)] at hmul
  have htotal := mul_le_mul_of_nonneg_left href (show 0 ≤ 1 + ((n : ℝ) + b) / (n + 2) by positivity)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

theorem adaptive_witness (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ z : Sample t, z.1 ∈ leaves t ∧
      Admissible (Candidate (leaves t) p ℓ M) ℓ t z.2 ∧
      objective ℓ t a b z ≤ adaptiveBound p ℓ t a b := by
  induction t generalizing a b with
  | leaf i =>
    refine ⟨(i, PUnit.unit), by simp [leaves], Or.inl ⟨i, by simp [leaves], rfl⟩, ?_⟩
    simp [objective, cost, rootLabel, rootReference, adaptiveBound]
  | node x n kids ih =>
    let q := adaptiveStep p n a b
    have hq : 0 ≤ q := by unfold q adaptiveStep; split_ifs <;> positivity
    choose z hm had hc using fun i => ih i (hu.1 i) 1 q (by norm_num) hq
    have hkids (i) : Admissible (Candidate (leaves (.node x n kids)) p ℓ M)
        ℓ (kids i) (z i).2 :=
      admissible_mono ℓ (fun _ hy => candidate_mono ℓ M p (child_leaves_subset x n kids i) hy)
        (kids i) (z i).2 (had i)
    have hsum : (∑ i, (q * dist x (rootReference ℓ (kids i)) +
        objective ℓ (kids i) 1 q (z i))) ≤ adaptiveBound p ℓ (.node x n kids) a b := by
      rw [adaptiveBound]
      exact Finset.sum_le_sum fun i _ => add_le_add_right (hc i) _
    by_cases h : n + 2 ≤ p ∧ a ≤ (n : ℝ)
    · have hinj := representative_injective hu.2 z hm
      have hmed := representative_median ℓ M p hM h.1 z hinj x
      have hlocal := local_estimate n x (M (representativeSet z))
        (fun i => rootReference ℓ (kids i)) (fun i => rootLabel ℓ (kids i) (z i).2)
        (fun i => ℓ (z i).1) (fun i => cost ℓ (kids i) (z i).2) a b ha hb hmed
      let f := fun j : Fin (n + 2) => objective ℓ (.node x n kids) a b
        ((z j).1, (M (representativeSet z), fun i => (z i).2))
      obtain ⟨j, _, hj⟩ := Law.exists_mem_le (Law.uniform fun i : Fin (n + 2) => i) f
      refine ⟨((z j).1, (M (representativeSet z), fun i => (z i).2)),
        child_leaves_subset x n kids j (hm j),
        ⟨Or.inr ⟨_, representativeSet_subset x z hm, representativeSet_nonempty z,
          by rw [representativeSet_card z hinj]; exact h.1, rfl⟩, hkids⟩, hj.trans (le_trans ?_ hsum)⟩
      simpa only [f, Law.uniform, Law.expect, objective, cost, rootLabel, rootReference,
        q, adaptiveStep, ite_eq_left h, one_mul, Nat.cast_add, Nat.cast_one, add_assoc,
        one_add_one_eq_two] using hlocal
    · obtain ⟨j, hj⟩ := leaf_estimate n x (fun i => rootReference ℓ (kids i))
        (fun i => rootLabel ℓ (kids i) (z i).2)
        (fun i => ℓ (z i).1) (fun i => cost ℓ (kids i) (z i).2) b hb
      have hjmem := child_leaves_subset x n kids j (hm j)
      refine ⟨((z j).1, (ℓ (z j).1, fun i => (z i).2)), hjmem,
        ⟨Or.inl ⟨_, hjmem, rfl⟩, hkids⟩, le_trans ?_ hsum⟩
      simpa only [objective, cost, rootLabel, rootReference, q, adaptiveStep, ite_eq_right h,
        one_mul, dist_self, mul_zero, add_zero] using hj

theorem adaptive_candidate_bound (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) :
    ∃ A : Labeling t, Admissible (Candidate (leaves t) p ℓ M) ℓ t A ∧
      cost ℓ t A ≤ adaptiveBound p ℓ t 0 0 := by
  obtain ⟨z, _, had, hcost⟩ := adaptive_witness ℓ M p hM t hu 0 0 le_rfl le_rfl
  exact ⟨z.2, had, by simpa [objective] using hcost⟩

theorem adaptive_algorithm_bound (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) :
    algorithmCost p ℓ M t ≤ adaptiveBound p ℓ t 0 0 := by
  obtain ⟨A, hA, hcost⟩ := adaptive_candidate_bound ℓ M p hM t hu
  exact (algorithmCost_le ℓ M p t A hA).trans hcost

theorem adaptive_algorithm_ratio (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) :
    algorithmCost p ℓ M t ≤ adaptiveFactor p t 0 0 * referenceCost ℓ t :=
  (adaptive_algorithm_bound ℓ M p hM t hu).trans (adaptiveBound_le_factor ℓ p t 0 0)

theorem adaptive_edge_candidate (p : ℕ) (hM : MedianSpec p ℓ M)
    (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right)) :
    ∃ A : Labeling left, ∃ B : Labeling right,
      Admissible (Candidate (leaves left ∪ leaves right) p ℓ M) ℓ left A ∧
      Admissible (Candidate (leaves left ∪ leaves right) p ℓ M) ℓ right B ∧
      edgeCost ℓ left right A B ≤
        dist (rootReference ℓ left) (rootReference ℓ right) +
          adaptiveBound p ℓ left 1 1 + adaptiveBound p ℓ right 1 1 := by
  rcases adaptive_candidate_bound ℓ M p hM (edgeJoin ℓ left right)
      (edgeJoin_unique ℓ left right hl hr hdis)
    with ⟨A, hA, hcost⟩
  have hleft : Admissible (Candidate (leaves left ∪ leaves right) p ℓ M)
      ℓ left (A.2 0) := by
    simpa only [edgeJoin_leaves, twoChildren, ite_eq_left rfl] using! hA.2 0
  have hright : Admissible (Candidate (leaves left ∪ leaves right) p ℓ M)
      ℓ right (A.2 1) := by
    simpa [twoChildren] using hA.2 1
  refine ⟨A.2 0, A.2 1, hleft, hright, ?_⟩
  have hcollapse := collapse_root_edge ℓ left right (A.2 0) (A.2 1) A.1
  simp only [edgeJoin, cost, adaptiveBound, adaptiveStep, twoChildren] at hcost
  simp at hcost
  dsimp [edgeCost]
  linarith

/-- The exact source candidate objective on the original, unsplit edge. -/
theorem adaptive_edge_bound (p : ℕ) (hM : MedianSpec p ℓ M)
    (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right)) :
    edgeAlgorithmCost p ℓ M left right ≤
      dist (rootReference ℓ left) (rootReference ℓ right) +
        adaptiveBound p ℓ left 1 1 + adaptiveBound p ℓ right 1 1 := by
  rcases adaptive_edge_candidate ℓ M p hM left right hl hr hdis with
    ⟨A, B, hA, hB, hcost⟩
  have hle : edgeAlgorithmCost p ℓ M left right ≤ edgeCost ℓ left right A B := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨U, V, _, _, rfl⟩
      exact add_nonneg (add_nonneg (cost_nonneg ℓ left U) (cost_nonneg ℓ right V)) dist_nonneg
    · exact ⟨A, B, hA, hB, rfl⟩
  exact hle.trans hcost

/-- Full coefficient-ratio theorem for an arbitrary selected edge of a tree. -/
theorem adaptive_edge_ratio (p : ℕ) (hM : MedianSpec p ℓ M)
    (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right))
    (R : ℝ) (hR : 1 ≤ R)
    (hcl : adaptiveFactor p left 1 1 ≤ R) (hcr : adaptiveFactor p right 1 1 ≤ R) :
    edgeAlgorithmCost p ℓ M left right ≤
      R * (referenceCost ℓ left + referenceCost ℓ right +
        dist (rootReference ℓ left) (rootReference ℓ right)) := by
  have hbase := adaptive_edge_bound ℓ M p hM left right hl hr hdis
  have hleft := (adaptiveBound_le_factor ℓ p left 1 1).trans (mul_le_mul_of_nonneg_right hcl
    (cost_nonneg ℓ left (referenceLabeling _)))
  have hright := (adaptiveBound_le_factor ℓ p right 1 1).trans (mul_le_mul_of_nonneg_right hcr
    (cost_nonneg ℓ right (referenceLabeling _)))
  have hedge := mul_le_mul_of_nonneg_right hR
    (show 0 ≤ dist (rootReference ℓ left) (rootReference ℓ right) from dist_nonneg)
  simp only [one_mul] at hedge
  unfold referenceCost
  unfold referenceCost at hleft hright
  nlinarith

theorem adaptive_edge_guarantee (p : ℕ) (hM : MedianSpec p ℓ M)
    (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right)) :
    max 1 (max (adaptiveFactor p left 1 1) (adaptiveFactor p right 1 1)) < 2 ∧
    edgeAlgorithmCost p ℓ M left right ≤
      max 1 (max (adaptiveFactor p left 1 1) (adaptiveFactor p right 1 1)) *
      (referenceCost ℓ left + referenceCost ℓ right +
        dist (rootReference ℓ left) (rootReference ℓ right)) := by
  refine ⟨max_lt (by norm_num) (max_lt (adaptiveFactor_lt_two p left 1 1 (by norm_num))
    (adaptiveFactor_lt_two p right 1 1 (by norm_num))), ?_⟩
  exact adaptive_edge_ratio ℓ M p hM left right hl hr hdis _ (le_max_left ..)
    (le_trans (le_max_left ..) (le_max_right ..)) (le_trans (le_max_right ..) (le_max_right ..))

/-- At budget three, compare the coefficient on a fan of arity d greater than
three below a ternary root with the finite-leaf factor for 3d leaves. -/
theorem fan_gap (n : ℕ) (hn : 3 < n + 2) :
    adaptiveStep 3 1 0 0 = 1 ∧
    adaptiveStep 3 n 1 1 = 2 - 1 / ((n : ℝ) + 2) ∧
    adaptiveStep 3 n 1 1 < 2 - 2 / (3 * ((n : ℝ) + 2)) := by
  have hd : (0 : ℝ) < n + 2 := by positivity
  have he : adaptiveStep 3 n 1 1 = 2 - 1 / ((n : ℝ) + 2) := by
    unfold adaptiveStep
    rw [ite_eq_right (by exact fun h => hn.not_ge h.1)]
    field_simp
    ring
  refine ⟨by norm_num [adaptiveStep], he, ?_⟩
  rw [he]
  apply sub_lt_sub_left
  field_simp
  linarith

end SteinerTopology.Tree
