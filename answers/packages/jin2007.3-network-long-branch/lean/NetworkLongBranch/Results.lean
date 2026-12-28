module

public import NetworkLongBranch.Model

@[expose] public section

open NetworkLongBranch Finset

namespace NetworkLongBranchChallenge

private def boundedReach (edges : TreeEdges) : ℕ → Vertex → Vertex → Prop
  | 0, u, v => u = v
  | n+1, u, v => u = v ∨ ∃ w, (u,w) ∈ edges ∧ boundedReach edges n w v

private instance reachDecidable (edges : TreeEdges) (n : ℕ) (u v : Vertex) :
    Decidable (boundedReach edges n u v) := by
  induction n generalizing u v with
  | zero =>
    unfold boundedReach
    infer_instance
  | succ n ih =>
    letI (w : Vertex) := ih w v
    unfold boundedReach
    infer_instance

private theorem boundedReach_sound (edges : TreeEdges) (n : ℕ) {u v : Vertex}
    (h : boundedReach edges n u v) :
    Relation.ReflTransGen (fun a b => (a,b) ∈ edges) u v := by
  induction n generalizing u with
  | zero =>
    change u = v at h
    subst u
    exact .refl
  | succ n ih =>
    rcases h with rfl | ⟨w, hed, hp⟩
    · exact .refl
    · exact Relation.ReflTransGen.head hed (ih hp)

private def closed (edges : TreeEdges) : Prop :=
  ∀ u v w : Vertex, boundedReach edges 5 u v → (v,w) ∈ edges → boundedReach edges 5 u w

private instance (edges : TreeEdges) : Decidable (closed edges) := by
  unfold closed
  infer_instance

private theorem reach_iff (edges : TreeEdges) (hc : closed edges) (u v : Vertex) :
    Relation.ReflTransGen (fun a b => (a,b) ∈ edges) u v ↔ boundedReach edges 5 u v := by
  refine ⟨fun h => ?_, fun h => boundedReach_sound edges 5 h⟩
  induction h with
  | refl => exact Or.inl rfl
  | tail _ edge ih => exact hc u _ _ ih edge

private def finiteRealizes (edges : TreeEdges) (q : Split) : Prop :=
  ∃ e ∈ edges,
    (∀ i, boundedReach edges 5 e.2 (tipVertex i) ↔ side q i) ∨
    (∀ i, boundedReach edges 5 e.2 (tipVertex i) ↔ ¬ side q i)

private instance (edges : TreeEdges) (q : Split) : Decidable (finiteRealizes edges q) := by
  unfold finiteRealizes side
  infer_instance

private theorem realizes_iff (edges : TreeEdges) (hc : closed edges) (q : Split) :
    realized edges q ↔ finiteRealizes edges q := by
  simp only [realized, finiteRealizes, reach_iff edges hc]

theorem explicit_displays (q : Split) :
    (realized (explicitSwitch 2 false) q ↔ q = .abCD) ∧
    (realized (explicitSwitch 3 false) q ↔ q = .abCD) ∧
    (realized (explicitSwitch 2 true) q ↔ q = .acBD) ∧
    (realized (explicitSwitch 3 true) q ↔ q = .adBC) := by
  have hAB : closed (explicitSwitch 2 false) := by decide +kernel
  have hCD : closed (explicitSwitch 3 false) := by decide +kernel
  have hAC : closed (explicitSwitch 2 true) := by decide +kernel
  have hAD : closed (explicitSwitch 3 true) := by decide +kernel
  rw [realizes_iff _ hAB, realizes_iff _ hCD, realizes_iff _ hAC, realizes_iff _ hAD]
  cases q <;> decide +kernel

private theorem cherry_lower {k : ℕ} (x y a : Fin k) :
    stepCost x y ≤ stepCost a x + stepCost a y := by
  by_cases hx : a = x <;> by_cases hy : a = y <;> by_cases hxy : x = y <;>
    simp_all [stepCost]

private theorem cherry_attain {k : ℕ} (x y a : Fin k) (h : a = x ∨ a = y) :
    stepCost a x + stepCost a y = stepCost x y := by
  rcases h with rfl | rfl <;> simp [stepCost, eq_comm]

private theorem cherry_extra {k : ℕ} {x y a : Fin k} (hx : a ≠ x) (hy : a ≠ y) :
    stepCost x y + 1 ≤ stepCost a x + stepCost a y := by
  by_cases hxy : x = y <;> simp [stepCost, hx, hy, hxy]

private theorem fitch_minimum {k : ℕ} (w x y z : Fin k) :
    IsLeast {c | ∃ a b : Fin k, c =
      stepCost a b + (stepCost a w + stepCost a x) + (stepCost b y + stepCost b z)}
      (fitchMinimum w x y z) := by
  by_cases hs : w = y ∨ w = z ∨ x = y ∨ x = z
  · have common : ∃ v, (v = w ∨ v = x) ∧ (v = y ∨ v = z) := by
      rcases hs with h | h | h | h
      · exact ⟨w, Or.inl rfl, Or.inl h⟩
      · exact ⟨w, Or.inl rfl, Or.inr h⟩
      · exact ⟨x, Or.inr rfl, Or.inl h⟩
      · exact ⟨x, Or.inr rfl, Or.inr h⟩
    obtain ⟨v, hl, hr⟩ := common
    refine ⟨⟨v, v, ?_⟩, ?_⟩
    · rw [cherry_attain w x v hl, cherry_attain y z v hr]
      simp [fitchMinimum, hs, stepCost]
    · rintro c ⟨a, b, rfl⟩
      have hl := cherry_lower w x a
      have hr := cherry_lower y z b
      simp only [fitchMinimum, hs, ite_true, Nat.add_zero]
      omega
  · refine ⟨⟨w, y, ?_⟩, ?_⟩
    · rw [cherry_attain w x w (Or.inl rfl), cherry_attain y z y (Or.inl rfl)]
      have hw : w ≠ y := fun he => hs (Or.inl he)
      rw [fitchMinimum, ite_eq_right hs, show stepCost w y = 1 by simp [stepCost, hw]]
      omega
    · rintro c ⟨a, b, rfl⟩
      have hl := cherry_lower w x a
      have hr := cherry_lower y z b
      simp only [fitchMinimum, hs, ite_false]
      by_cases hab : a = b
      · subst b
        by_cases hleft : a = w ∨ a = x
        · have hay : a ≠ y := by
            intro he
            rcases hleft with h | h
            · exact hs (Or.inl (h.symm.trans he))
            · exact hs (Or.inr (Or.inr (Or.inl (h.symm.trans he))))
          have haz : a ≠ z := by
            intro he
            rcases hleft with h | h
            · exact hs (Or.inr (Or.inl (h.symm.trans he)))
            · exact hs (Or.inr (Or.inr (Or.inr (h.symm.trans he))))
          have hextra := cherry_extra hay haz
          omega
        · have hextra : stepCost w x + 1 ≤ stepCost a w + stepCost a x :=
            cherry_extra (fun h => hleft (Or.inl h)) (fun h => hleft (Or.inr h))
          omega
      · rw [show stepCost a b = 1 by simp [stepCost, hab]]
        omega

private theorem quartet_edge_minimum {k : ℕ} (χ : Fin 4 → Fin k) (q : Split) :
    IsLeast {c | ∃ a b : Fin k, c = internalCost q χ a b} (quartetFitch χ q) := by
  have hn (a b : Fin k) : internalCost q χ a b =
      (match q with
        | .abCD => stepCost a b + (stepCost a (χ 0) + stepCost a (χ 1)) +
            (stepCost b (χ 2) + stepCost b (χ 3))
        | .acBD => stepCost a b + (stepCost a (χ 0) + stepCost a (χ 2)) +
            (stepCost b (χ 1) + stepCost b (χ 3))
        | .adBC => stepCost a b + (stepCost a (χ 0) + stepCost a (χ 3)) +
            (stepCost b (χ 1) + stepCost b (χ 2))) := by
    cases q <;> simp [internalCost, Fin.sum_univ_four, side, partner] <;> omega
  simp_rw [hn]
  cases q
  · exact fitch_minimum (χ 0) (χ 1) (χ 2) (χ 3)
  · exact fitch_minimum (χ 0) (χ 2) (χ 1) (χ 3)
  · exact fitch_minimum (χ 0) (χ 3) (χ 1) (χ 2)

private theorem informative_state_count {k : ℕ} (χ : Fin 4 → Fin k) (q : Split)
    (h : IsInformative χ q) : stateCount χ = 2 := by
  obtain ⟨w, x, hne, hw, hx⟩ := h
  have hzero : χ 0 = w := hw 0 (Or.inl rfl)
  have hother : ∃ i : Fin 4, ¬ side q i := by
    cases q <;> unfold side <;> decide +kernel
  obtain ⟨i, hi⟩ := hother
  have hi_value := hx i hi
  have he : univ.image χ = {w,x} := by
    ext s
    constructor
    · rintro hs
      obtain ⟨j, _, rfl⟩ := mem_image.mp hs
      by_cases hj : side q j
      · simp [hw j hj]
      · simp [hx j hj]
    · simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl)
      · exact mem_image.mpr ⟨0, mem_univ _, hzero⟩
      · exact mem_image.mpr ⟨i, mem_univ _, hi_value⟩
  simp [stateCount, he, hne]

private def recode {k : ℕ} (χ : Fin 4 → Fin k) (i : Fin 4) : Fin 4 :=
  if χ i = χ 0 then 0 else if χ i = χ 1 then 1 else if χ i = χ 2 then 2 else 3

private theorem decode {k : ℕ} (χ : Fin 4 → Fin k) (i : Fin 4) :
    χ (recode χ i) = χ i := by
  unfold recode
  split_ifs with h0 h1 h2
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · fin_cases i <;> simp_all

private theorem recode_eq {k : ℕ} (χ : Fin 4 → Fin k) (i j : Fin 4) :
    recode χ i = recode χ j ↔ χ i = χ j := by
  constructor
  · intro h
    simpa only [decode] using congrArg χ h
  · intro h
    simp only [recode, h]

private theorem recode_informative {k : ℕ} (χ : Fin 4 → Fin k) (q : Split) :
    IsInformative (recode χ) q ↔ IsInformative χ q := by
  have hzero : side q 0 := Or.inl rfl
  have hj : ∃ j : Fin 4, ¬ side q j := by
    cases q <;> unfold side <;> decide +kernel
  obtain ⟨j, hj⟩ := hj
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    have hne : χ 0 ≠ χ j := by
      intro he
      have h := (recode_eq χ 0 j).2 he
      rw [ha 0 hzero, hb j hj] at h
      exact hab h
    exact ⟨χ 0, χ j, hne, fun i hi => (recode_eq χ i 0).1 ((ha i hi).trans (ha 0 hzero).symm),
      fun i hi => (recode_eq χ i j).1 ((hb i hi).trans (hb j hj).symm)⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    have hne : recode χ 0 ≠ recode χ j := by
      intro he
      have h := (recode_eq χ 0 j).1 he
      rw [ha 0 hzero, hb j hj] at h
      exact hab h
    exact ⟨recode χ 0, recode χ j, hne, fun i hi => (recode_eq χ i 0).2 ((ha i hi).trans (ha 0 hzero).symm),
      fun i hi => (recode_eq χ i j).2 ((hb i hi).trans (hb j hj).symm)⟩

private theorem recode_state_count {k : ℕ} (χ : Fin 4 → Fin k) :
    stateCount (recode χ) = stateCount χ := by
  let R := univ.image (recode χ)
  have hi : Set.InjOn χ (R : Set (Fin 4)) := by
    intro a ha b hb h
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    rw [decode χ i, decode χ j] at h
    exact (recode_eq χ i j).2 h
  have hR : R.image χ = univ.image χ := by
    simp only [R, image_image, Function.comp_def, decode]
  unfold stateCount
  change R.card = (univ.image χ).card
  rw [← hR, card_image_of_injOn hi]

private theorem finite_cost_table :
    ∀ a b c d : Fin 4, ∀ q : Split, siteTreeCost q ![a,b,c,d] =
      quartetFitch ![a,b,c,d] q := by
  decide +kernel

/-- The character class cost equals the minimum over both internal assignments. -/
theorem quartet_cost {k : ℕ} (χ : Fin 4 → Fin k) (q : Split) :
    IsLeast {c | ∃ a b : Fin k, c = internalCost q χ a b} (siteTreeCost q χ) := by
  have he : ![recode χ 0, recode χ 1, recode χ 2, recode χ 3] = recode χ := by
    funext i
    fin_cases i <;> rfl
  have hfinite := finite_cost_table (recode χ 0) (recode χ 1) (recode χ 2) (recode χ 3) q
  rw [he] at hfinite
  have hc : siteTreeCost q (recode χ) = siteTreeCost q χ := by
    simp [siteTreeCost, recode_state_count, recode_informative]
  have hf : quartetFitch (recode χ) q = quartetFitch χ q := by
    cases q <;> simp [quartetFitch, fitchMinimum, stepCost, recode_eq]
  rw [hc, hf] at hfinite
  rw [hfinite]
  exact quartet_edge_minimum χ q

theorem fixed_tree_optimum (p : Split → ℚ) (hn : ∀ q, 0 ≤ p q)
    (hgap : p .acBD < p .adBC) :
    ∀ D, Allowed D →
      (massCovered p D ≤ massCovered p (displaySet .adBC)) ∧
      (massCovered p D = massCovered p (displaySet .adBC) →
        D = displaySet .adBC) := by
  intro D hD
  have hb := hD.1
  by_cases hd : Split.adBC ∈ D
  · have he : D = displaySet .adBC := by
      apply Eq.symm
      have hcard : (displaySet .adBC).card = 2 := by decide
      apply eq_of_subset_of_card_le _ (hD.2.trans_eq hcard.symm)
      intro q hq
      simp only [displaySet, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hb
      · exact hd
    simp [he]
  · have hsub : D ⊆ displaySet .acBD := by
      intro q hq
      cases q with
      | abCD => simp [displaySet]
      | acBD => simp [displaySet]
      | adBC => exact (hd hq).elim
    have hle : massCovered p D ≤ massCovered p (displaySet .acBD) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hn q)
    have hlt : massCovered p (displaySet .acBD) < massCovered p (displaySet .adBC) := by
      have h₁ : massCovered p (displaySet .acBD) = p .abCD + p .acBD := by
        simp [massCovered, displaySet]
      have h₂ : massCovered p (displaySet .adBC) = p .abCD + p .adBC := by
        simp [massCovered, displaySet]
      rw [h₁, h₂]
      exact add_lt_add_right hgap _
    exact ⟨hle.trans hlt.le, fun h => False.elim ((hle.trans_lt hlt).ne h)⟩

private def indicator (χ : Fin 4 → Fin 2) (q : Split) : ℚ :=
  if IsInformative χ q then 1 else 0

private def binaryIdentity (χ : Fin 4 → Fin 2) : Prop :=
    (4 * (indicator χ .adBC - indicator χ .acBD) =
      sign (χ 0) * sign (χ 3) + sign (χ 1) * sign (χ 2) -
        sign (χ 0) * sign (χ 2) - sign (χ 1) * sign (χ 3)) ∧
    (4 * (indicator χ .adBC - indicator χ .abCD) =
      sign (χ 0) * sign (χ 3) + sign (χ 1) * sign (χ 2) -
        sign (χ 0) * sign (χ 1) - sign (χ 2) * sign (χ 3))

private instance (χ : Fin 4 → Fin 2) : Decidable (binaryIdentity χ) := by
  unfold binaryIdentity
  infer_instance

private theorem binary_vectors : ∀ a b c d : Fin 2, binaryIdentity ![a,b,c,d] := by
  decide +kernel

private theorem binary_pattern (χ : Fin 4 → Fin 2) : binaryIdentity χ := by
  have h : ![χ 0, χ 1, χ 2, χ 3] = χ := by
    funext i
    fin_cases i <;> rfl
  exact h ▸ binary_vectors (χ 0) (χ 1) (χ 2) (χ 3)

theorem binary_margins (p : (Fin 4 → Fin 2) → ℚ) :
    4 * (informativeMass p .adBC - informativeMass p .acBD) =
      correlation p 0 3 + correlation p 1 2 - correlation p 0 2 - correlation p 1 3 ∧
    4 * (informativeMass p .adBC - informativeMass p .abCD) =
      correlation p 0 3 + correlation p 1 2 - correlation p 0 1 - correlation p 2 3 := by
  have hi (χ : Fin 4 → Fin 2) (q : Split) :
      (if IsInformative χ q then p χ else 0) = p χ * indicator χ q := by
    unfold indicator
    split <;> simp_all
  simp only [informativeMass, hi, correlation, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  constructor <;> apply sum_congr rfl <;> intro χ _
  · have h := congrArg (fun z : ℚ => p χ * z) (binary_pattern χ).1
    linear_combination h
  · have h := congrArg (fun z : ℚ => p χ * z) (binary_pattern χ).2
    linear_combination h

theorem binary_fidelity_region (p : (Fin 4 → Fin 2) → ℚ) (a d beta : ℚ)
    (hAD : 0 ≤ correlation p 0 3) (hBC : beta ≤ correlation p 1 2)
    (hAC : correlation p 0 2 ≤ a) (hBD : correlation p 1 3 ≤ d)
    (hAB : correlation p 0 1 ≤ a) (hCD : correlation p 2 3 ≤ d) :
    (beta - a - d) / 4 ≤ informativeMass p .adBC - informativeMass p .abCD ∧
    (beta - a - d) / 4 ≤ informativeMass p .adBC - informativeMass p .acBD := by
  obtain ⟨h₁, h₀⟩ := binary_margins p
  constructor <;> linarith

theorem equal_input_score_region (k : ℚ) (a d beta : ℚ) (p : Split → ℚ)
    (hk : 1 < k) (hregion : k * (1 - beta) < beta * (1 - a) * (1 - d))
    (hbad : beta * (1 - a) * (1 - d) * (k - 1) / (k * k) ≤ p .adBC)
    (hbase : p .abCD ≤ (1 - beta) * (k - 1) / k)
    (htrue : p .acBD ≤ (1 - beta) * (k - 1) / k) :
    p .abCD < p .adBC ∧ p .acBD < p .adBC := by
  have hk0 : 0 < k := by linarith
  have hstrict : (1 - beta) * (k - 1) / k <
      beta * (1 - a) * (1 - d) * (k - 1) / (k * k) := by
    rw [show (1 - beta) * (k - 1) / k = (k * (1 - beta) * (k - 1)) / (k * k) by
      field_simp]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hregion (by linarith))
      (mul_pos hk0 hk0)
  exact ⟨hbase.trans_lt (hstrict.trans_le hbad), htrue.trans_lt (hstrict.trans_le hbad)⟩

theorem linked_count_identity {L k : ℕ} (characters : Fin L → Fin 4 → Fin k)
    (categories : Fin L → Option Split)
    (hc : ∀ i q, categories i = some q ↔ IsInformative (characters i) q) :
    (fixedBackboneBlockCost .acBD characters : ℚ) -
      (fixedBackboneBlockCost .adBC characters : ℚ) = countGap categories := by
  let B (i : Fin L) : ℕ := stateCount (characters i) - 1 +
    if ∃ r, IsInformative (characters i) r then 1 else 0
  have hc' (i : Fin L) (q : Split) : (siteTreeCost q (characters i) : ℚ) =
      (B i : ℚ) - if categories i = some q then 1 else 0 := by
    by_cases hi : IsInformative (characters i) q
    · have hsc := informative_state_count (characters i) q hi
      have hany : ∃ r, IsInformative (characters i) r := ⟨q, hi⟩
      norm_num [siteTreeCost, B, hi, hsc, hany, (hc i q).2 hi]
    · have hn : categories i ≠ some q := fun he => hi ((hc i q).1 he)
      simp [siteTreeCost, B, hi, hn]
  have hblock (q : Split) : (blockTreeCost q characters : ℚ) =
      (∑ i, (B i : ℚ)) - (classCount categories q : ℚ) := by
    simp only [blockTreeCost, Nat.cast_sum, hc', sum_sub_distrib]
    congr 1
    rw [← sum_filter]
    simp [classCount]
  have hmin (u v c : ℚ) : min (c-u) (c-v) = c - max u v := by
    rcases le_total u v with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]
    · rw [max_eq_left h, min_eq_left (by linarith)]
  simp only [fixedBackboneBlockCost, Nat.cast_min, hblock, hmin, countGap]
  push_cast
  ring

end NetworkLongBranchChallenge
