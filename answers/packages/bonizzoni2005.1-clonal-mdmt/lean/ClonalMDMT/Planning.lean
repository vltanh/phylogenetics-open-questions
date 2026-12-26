import ClonalMDMT.Paths

namespace ClonalMDMT

/-- Lower half of the exact recurrence, for every marked clonal tree. -/
theorem dp_lower {T : Shape} (P : Plan T) {k : ℕ} (hh : P.height ≤ k) :
    dp T k ≤ P.cost := by
  induction P generalizing k with
  | leaf => simp [dp, Plan.cost]
  | @dup w L R l r ihL ihR =>
      have hl : l.height ≤ k := le_trans (le_max_left _ _) hh
      have hr : r.height ≤ k := le_trans (le_max_right _ _) hh
      have il := ihL hl
      have ir := ihR hr
      cases k with
      | zero => simp only [dp, Plan.cost]; omega
      | succ k =>
          apply le_trans (min_le_left _ _)
          simp only [Plan.cost]
          omega
  | @split w L R l r ihL ihR =>
      cases k with
      | zero => simp [Plan.height] at hh
      | succ k =>
          have hl : l.height ≤ k := by
            have := le_max_left l.height r.height
            simp only [Plan.height] at hh
            omega
          have hr : r.height ≤ k := by
            have := le_max_right l.height r.height
            simp only [Plan.height] at hh
            omega
          have il := ihL hl
          have ir := ihR hr
          apply le_trans (min_le_right _ _)
          simp only [Plan.cost]
          omega

/-- Every recurrence entry is attained by an actual marked tree. -/
theorem dp_attained (T : Shape) (k : ℕ) :
    ∃ P : Plan T, P.height ≤ k ∧ P.cost = dp T k := by
  induction T generalizing k with
  | leaf => exact ⟨.leaf, by simp [Plan.height], by simp [Plan.cost, dp]⟩
  | fork w L R ihL ihR =>
      cases k with
      | zero =>
          obtain ⟨l, hl, el⟩ := ihL 0
          obtain ⟨r, hr, er⟩ := ihR 0
          exact ⟨.dup l r, max_le hl hr, by simp [Plan.cost, dp, el, er]⟩
      | succ k =>
          by_cases h : w + dp L (k + 1) + dp R (k + 1) ≤ dp L k + dp R k
          · obtain ⟨l, hl, el⟩ := ihL (k + 1)
            obtain ⟨r, hr, er⟩ := ihR (k + 1)
            exact ⟨.dup l r, max_le hl hr, by simp [dp, min_eq_left h, Plan.cost, el, er]⟩
          · obtain ⟨l, hl, el⟩ := ihL k
            obtain ⟨r, hr, er⟩ := ihR k
            refine ⟨.split l r, ?_, ?_⟩
            · have := max_le hl hr
              simp only [Plan.height]
              omega
            · simp [dp, min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h)), Plan.cost, el, er]

theorem dp_antitone (T : Shape) {j k : ℕ} (h : j ≤ k) : dp T k ≤ dp T j := by
  obtain ⟨P, hh, hc⟩ := dp_attained T j
  rw [← hc]
  exact dp_lower P (le_trans hh h)

theorem table_cells (T : Shape) (p : ℕ) :
    tableCells T p = (p + 1) * T.nodeCount := by
  induction T with
  | leaf => simp [tableCells, Shape.nodeCount]
  | fork w L R ihL ihR =>
      simp only [tableCells, Shape.nodeCount, ihL, ihR]
      ring

theorem optimum_le (T : Shape) {k p : ℕ} (h : k ≤ p) :
    optimum T p ≤ k + dp T k := by
  induction p with
  | zero =>
      obtain rfl := Nat.le_zero.mp h
      simp [optimum]
  | succ p ih =>
      by_cases hk : k ≤ p
      · exact le_trans (min_le_left _ _) (ih hk)
      · have : k = p + 1 := by omega
        subst k
        exact min_le_right _ _

theorem optimum_attained (T : Shape) (p : ℕ) :
    ∃ k ≤ p, optimum T p = k + dp T k := by
  induction p with
  | zero => exact ⟨0, le_refl _, by simp [optimum]⟩
  | succ p ih =>
      by_cases h : optimum T p ≤ p + 1 + dp T (p + 1)
      · obtain ⟨k, hk, he⟩ := ih
        exact ⟨k, Nat.le_succ_of_le hk, by simpa [optimum, min_eq_left h] using he⟩
      · exact ⟨p + 1, le_refl _, by simp [optimum, min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]⟩

/-- The depth budget and exact cost extracted from a genuine clone placement. -/
theorem clone_plan {S : Species α} (hu : S.unique) {a : α} {A : Path}
    (ha : LeafAt S A a) {T : Shape} {p : Path} (M : Placement S (clone a T) p) :
    ∃ P : Plan T, p.length + P.height ≤ A.length ∧ P.cost = M.cost := by
  induction T generalizing p with
  | leaf =>
      cases M with
      | leaf hm =>
          have he := leaf_path_unique hu hm ha
          subst p
          exact ⟨.leaf, by simp [Plan.height], rfl⟩
  | fork w L R ihL ihR =>
      cases M with
      | @fork _ _ _ _ q r hl hr l rr =>
          obtain ⟨pl, hpl, epl⟩ := ihL l
          obtain ⟨pr, hpr, epr⟩ := ihR rr
          by_cases hd : p = q ∨ p = r
          · have hql := prefix_length hl
            have hrl := prefix_length hr
            refine ⟨.dup pl pr, ?_, ?_⟩
            · simp only [Plan.height]
              have h₁ : p.length + pl.height ≤ A.length := by omega
              have h₂ : p.length + pr.height ≤ A.length := by omega
              omega
            · change w + pl.cost + pr.cost = l.cost + rr.cost + (if p = q ∨ p = r then w else 0)
              rw [if_pos hd, epl, epr]
              omega
          · have hql := prefix_strict hl (fun he => hd (Or.inl he))
            have hrl := prefix_strict hr (fun he => hd (Or.inr he))
            refine ⟨.split pl pr, ?_, ?_⟩
            · simp only [Plan.height]
              omega
            · change pl.cost + pr.cost = l.cost + rr.cost + (if p = q ∨ p = r then w else 0)
              rw [if_neg hd, Nat.add_zero, epl, epr]

/-- Count the duplication nodes on the singleton spine; all other steps are
strict descents along the species path to a. This is the model-to-DP reduction. -/
theorem spine_plan {S : Species α} (hu : S.unique) {a : α} {A : Path}
    (ha : LeafAt S A a) (bs : List α) (T : Shape) {p : Path}
    (M : Placement S (pad bs (clone a T)) p) :
    ∃ k ≤ bs.length, ∃ P : Plan T,
      p.length + (bs.length - k) + P.height ≤ A.length ∧ M.cost = k + P.cost := by
  induction bs generalizing p with
  | nil =>
      obtain ⟨P, hh, hc⟩ := clone_plan hu ha M
      refine ⟨0, by simp, P, by simpa using hh, ?_⟩
      change M.cost = 0 + P.cost
      rw [Nat.zero_add]
      exact hc.symm
  | cons b bs ih =>
      cases M with
      | @fork _ _ _ _ q r hl hr l rr =>
          cases l with
          | leaf hb =>
              obtain ⟨k, hk, P, hh, hc⟩ := ih rr
              by_cases hd : p = q ∨ p = r
              · have hpr := prefix_length hr
                refine ⟨k + 1, by simpa using Nat.succ_le_succ hk, P, ?_, ?_⟩
                · simp only [List.length_cons]
                  omega
                · change 0 + rr.cost + (if p = q ∨ p = r then 1 else 0) = k + 1 + P.cost
                  rw [if_pos hd, hc]
                  omega
              · have hpr := prefix_strict hr (fun he => hd (Or.inr he))
                refine ⟨k, Nat.le_succ_of_le hk, P, ?_, ?_⟩
                · simp only [List.length_cons]
                  omega
                · change 0 + rr.cost + (if p = q ∨ p = r then 1 else 0) = k + P.cost
                  simpa only [if_neg hd, Nat.zero_add, Nat.add_zero] using hc

theorem placement_lower {S : Species α} {a : α} {bs : List α} {T : Shape}
    (ht : Target S bs a) {p : Path} (M : Placement S (pad bs (clone a T)) p) :
    optimum T bs.length ≤ M.cost := by
  obtain ⟨A, ha, _⟩ := placement_leaf M (pad_mem bs (clone_mem a T))
  obtain ⟨k, hk, P, hh, hc⟩ := spine_plan ht.1 ha bs T M
  have hA := leaf_path_bound ha
  have hs : S.leaves.length = bs.length + 1 := by
    simpa using List.Perm.length_eq ht.2
  have hp : P.height ≤ k := by omega
  have hdp := dp_lower P hp
  have ho := optimum_le T hk
  omega

theorem weak_placement_lower {S : Species α} {a : α} {bs : List α} {T : Shape}
    (ht : Target S bs a) {p : Path} (M : WeakPlacement S (pad bs (clone a T)) p) :
    optimum T bs.length ≤ M.cost := by
  obtain ⟨q, N, _, hN⟩ := normalize M
  exact le_trans (placement_lower ht N) hN

end ClonalMDMT
