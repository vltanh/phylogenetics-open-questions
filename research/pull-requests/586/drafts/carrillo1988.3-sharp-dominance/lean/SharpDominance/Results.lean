module
public import SharpDominance.Defs
public section
noncomputable section
namespace SharpDominance
open Dir

theorem event_join (e : Edge k α) (s t : Dir) (R : List (Event α)) :
    run e s R - run e t R =
      match R with
      | [] => 0
      | u::_ => rebate e t (eventDir u) - rebate e s (eventDir u) := by
  cases R with
  | nil => simp [run]
  | cons u us =>
    by_cases hs : s = eventDir u <;> by_cases ht : t = eventDir u <;>
      simp [run, rebate, hs, ht, eq_comm] <;> ring

theorem projected_join (e : Edge k α) (P R : Aln k α) :
    run e tie (project e (P++R)) = run e tie (project e P) + run e (past e P) (project e R) ∧
    run e (past e P) (project e R) = run e tie (project e R) - rebate e (past e P) (first e R) := by
  -- Induct over the projected prefix, carrying the last non-double-gap type;
  -- compare the two last row indices to obtain exactly that type.
  sorry

theorem join_score (E : List (Edge k α)) (P R : Aln k α) :
    score E (P++R) = score E P + score E R -
      (E.map fun e => rebate e (past e P) (first e R)).sum := by
  induction E with
  | nil => simp [score]
  | cons e es ih =>
    obtain ⟨ha, hb⟩ := projected_join e P R
    simp only [score, List.map_cons, List.sum_cons] at ih ⊢
    linarith

theorem difference (E : List (Edge k α)) (P Q R : Aln k α) :
    score E (P++R) - score E (Q++R) = score E P - score E Q +
      (E.map fun e => gain e P Q (first e R)).sum := by
  induction E with
  | nil => simp [score]
  | cons e es ih =>
    obtain ⟨ha,hb⟩ := projected_join e P R
    obtain ⟨hc,hd⟩ := projected_join e Q R
    simp only [score, List.map_cons, List.sum_cons, gain] at ih ⊢
    linarith

theorem incumbent (E : List (Edge k α)) (P R : Aln k α) (w : Row k → List α)
    (L : Edge k α → ℝ) (hL : lowerBounds E P w L) (hr : spells R w) :
    score E P + (E.map L).sum ≤ score E (P++R) := by
  have projected : ∀ e ∈ E, projectedSpells (project e R) (w e.i) (w e.j) := by
    -- Filtering out double gaps preserves each emitted word.
    sorry
  induction E with
  | nil => simp [score]
  | cons e es ih =>
    have he := hL e (by simp) _ (projected e (by simp))
    have ht := ih (fun f hf => hL f (by simp [hf])) (fun f hf => projected f (by simp [hf]))
    have hj := (projected_join e P R).1
    simp only [score, List.map_cons, List.sum_cons] at ht ⊢
    linarith

theorem discard_cell (E : List (Edge k α)) (w : Row k → List α) (rep all : Set (Aln k α))
    (allowed : Aln k α → Prop) (U : ℝ) (hw : ∀ R, allowed R → spells R w)
    (cover : covered allowed E rep all) (high : ∀ P ∈ rep, ∃ L,
      lowerBounds E P w L ∧ U < score E P + (E.map L).sum) :
    ∀ Q ∈ all, ∀ R, allowed R → U < score E (Q++R) := by
  intro Q hQ R hR
  obtain ⟨P,hP,_,hcompare⟩ := cover Q hQ
  obtain ⟨L,hL,hU⟩ := high P hP
  exact lt_of_lt_of_le hU ((incumbent E P R w L hL (hw R hR)).trans (hcompare R hR))

theorem orientation_max (e : Edge k α) (s t f : Dir) :
    rebate e t f - rebate e s f ≤ rebate e t t - rebate e s t := by
  cases s <;> cases t <;> cases f <;> simp [rebate, price] <;>
    linarith [e.left_nonneg,e.right_nonneg]

theorem free_witness (E : List (Edge k α)) (P Q : Aln k α) (w : Row k → List α) :
    ∃ R, spells R w ∧ ∀ e ∈ E, first e R = if bothLive e w then past e Q else forcedDir e w := by
  -- Group live rows by the last rank in Q, emit first letters in decreasing
  -- rank classes and then concatenate the remaining letters one row at a time.
  sorry

theorem free_max (E : List (Edge k α)) (P Q : Aln k α) (w : Row k → List α) :
    IsGreatest (fullDiffs E P Q (fun R => spells R w))
      (score E P - score E Q + freeGain E P Q w) := by
  constructor
  · obtain ⟨R,hR,hw⟩ := free_witness E P Q w
    refine ⟨R,hR,?_⟩
    rw [difference]
    congr 1
    unfold freeGain
    exact congrArg List.sum (List.map_congr_left fun e he => by rw [hw e he])
  · rintro z ⟨R,hR,rfl⟩
    rw [difference]
    apply add_le_add_left
    -- On edges with an exhausted endpoint, spells forces the unique first
    -- direction. On each remaining edge apply orientation_max and sum.
    sorry

theorem dominance_iff (E : List (Edge k α)) (P Q : Aln k α)
    (allowed : Aln k α → Prop) (M : ℝ) (hm : IsGreatest (fullDiffs E P Q allowed) M) :
    (∀ R, allowed R → score E (P++R) ≤ score E (Q++R)) ↔ M ≤ 0 := by
  constructor
  · intro h
    obtain ⟨R,hr,he⟩ := hm.1
    rw [he]
    exact sub_nonpos.mpr (h R hr)
  · intro h R hr
    exact sub_nonpos.mp ((hm.2 ⟨R,hr,rfl⟩).trans h)

theorem free_iff (E : List (Edge k α)) (P Q : Aln k α) (w : Row k → List α) :
    (∀ R, spells R w → score E (P++R) ≤ score E (Q++R)) ↔
      score E P - score E Q + freeGain E P Q w ≤ 0 := by
  exact dominance_iff E P Q _ _ (free_max E P Q w)

theorem profile_max (E : List (Edge k α)) (P Q A B : Aln k α) (side : Finset (Row k))
    (ha : supported side A) (hb : supported sideᶜ B) (hc : ∀ e ∈ E, e.i ∈ side ∧ e.j ∉ side) :
    IsGreatest (fullDiffs E P Q (Merge A B))
      (score E P - score E Q + profileGain E P Q A B) := by
  -- Delete non-first marks in each full merge and lift compressed paths by
  -- flushing each side's skipped columns before its next anchor. Induct on
  -- the remaining pair of group lists; each edge is first decided on its
  -- earliest incident step and contributes the relevant row/column entry.
  sorry

theorem profile_iff (E : List (Edge k α)) (P Q A B : Aln k α) (side : Finset (Row k))
    (ha : supported side A) (hb : supported sideᶜ B) (hc : ∀ e ∈ E, e.i ∈ side ∧ e.j ∉ side) :
    (∀ R, Merge A B R → score E (P++R) ≤ score E (Q++R)) ↔
      score E P - score E Q + profileGain E P Q A B ≤ 0 := by
  exact dominance_iff E P Q _ _ (profile_max E P Q A B side ha hb hc)

theorem profile_le_free (E : List (Edge k α)) (P Q A B : Aln k α) (side : Finset (Row k))
    (ha : supported side A) (hb : supported sideᶜ B) (hc : ∀ e ∈ E, e.i ∈ side ∧ e.j ∉ side) :
    profileGain E P Q A B ≤ freeGain E P Q (suffixWords A B) := by
  obtain ⟨R,hm,he⟩ := (profile_max E P Q A B side ha hb hc).1
  have hs : spells R (suffixWords A B) := by
    -- Induct over the three Merge constructors, using disjoint support.
    sorry
  have bound := (free_max E P Q (suffixWords A B)).2 ⟨R,hs,rfl⟩
  linarith

theorem quadratic_gap (m : Nat) (hm : 0 < m) :
    let c := typeCol m
    let E := copies m
    let P := ([c [0],c [2],c [3],c [1]] : Aln (4*m) Unit)
    let Q := ([c [2],c [0],c [1],c [3]] : Aln (4*m) Unit)
    let A := [c [0,1]]
    let B := [c [2,3]]
    Merge [c [0],c [1]] [c [2],c [3]] P ∧ Merge [c [0],c [1]] [c [2],c [3]] Q ∧
      score E P = 8 * (m : ℝ)^2 ∧ score E Q = score E P ∧
      freeGain E P Q (suffixWords A B) = 2 * (m : ℝ)^2 ∧ profileGain E P Q A B = 0 := by
  -- The four cross types each occur m² times. Their two rows of signs are
  -- (-,-,+,+) and (+,-,+,-). The compressed grid has a single rectangle.
  sorry

end SharpDominance
