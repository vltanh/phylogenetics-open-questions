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
      simp [run, rebate, hs, ht, eq_comm]

private theorem project_cons (e : Edge k α) (c : Col k α) (P : Aln k α) :
    project e (c :: P) =
      if (c e.i).isSome || (c e.j).isSome then (c e.i, c e.j) :: project e P
      else project e P := by
  simp only [project, List.map_cons, List.filter_cons]

private theorem project_nil_ranks (e : Edge k α) (P : Aln k α) :
    project e P = [] ↔ lastRank P e.i = 0 ∧ lastRank P e.j = 0 := by
  induction P with
  | nil => simp [project, lastRank]
  | cons c P ih =>
    simp only [project, List.map_cons, List.filter_cons] at *
    by_cases hi : lastRank P e.i = 0 <;> by_cases hj : lastRank P e.j = 0 <;>
      cases hci : c e.i <;> cases hcj : c e.j <;>
      simp_all [lastRank]

private theorem project_append (e : Edge k α) (P R : Aln k α) :
    project e (P ++ R) = project e P ++ project e R := by
  simp [project, List.map_append, List.filter_append]

private theorem past_cons (e : Edge k α) (c : Col k α) (P : Aln k α) :
    past e (c :: P) =
      if project e P = [] then eventDir (c e.i, c e.j) else past e P := by
  simp only [project_nil_ranks]
  by_cases hi : lastRank P e.i = 0 <;> by_cases hj : lastRank P e.j = 0 <;>
    cases hci : c e.i <;> cases hcj : c e.j <;>
    simp [hi, hj, hci, hcj, past, lastRank, eventDir, sign]

private theorem past_project (e : Edge k α) (P : Aln k α) :
    past e P = ((project e P).getLast?.map eventDir).getD tie := by
  induction P with
  | nil => simp [past, lastRank, sign, project]
  | cons c P ih =>
    rw [past_cons, project_cons]
    by_cases h : project e P = [] <;>
      by_cases hv : (c e.i).isSome || (c e.j).isSome
    · simp [h, hv]
    · have hi : c e.i = none := by cases hci : c e.i <;> simp_all
      have hj : c e.j = none := by cases hcj : c e.j <;> simp_all
      simp [h, hi, hj, eventDir, sign]
    · rw [ite_eq_right h, ite_eq_left hv, List.getLast?_cons_of_ne_nil h, ih]
    · rw [ite_eq_right h, ite_eq_right hv, ih]

private theorem first_project (e : Edge k α) (R : Aln k α) :
    first e R = ((project e R).head?.map eventDir).getD tie := by
  unfold first
  rw [past_project]
  simp [project]

private theorem run_append (e : Edge k α) (d : Dir) (a b : List (Event α)) :
    run e d (a ++ b) = run e d a + run e ((a.getLast?.map eventDir).getD d) b := by
  induction a generalizing d with
  | nil => simp [run]
  | cons u us ih =>
    rw [List.cons_append, run, ih, run]
    cases us with
    | nil => simp [add_assoc]
    | cons v vs =>
      rw [List.getLast?_cons_cons]
      simp [List.getLast?_cons, add_assoc]

theorem projected_join (e : Edge k α) (P R : Aln k α) :
    run e tie (project e (P++R)) = run e tie (project e P) + run e (past e P) (project e R) ∧
    run e (past e P) (project e R) = run e tie (project e R) - rebate e (past e P) (first e R) := by
  constructor
  · rw [project_append, run_append, past_project]
  · rw [first_project]
    cases project e R with
    | nil => by_cases h : past e P = tie <;> simp [run, rebate, price, h]
    | cons u us =>
      have ht : rebate e tie (eventDir u) = 0 := by cases eventDir u <;> simp [rebate, price]
      have h : run e (past e P) (u :: us) - run e tie (u :: us) =
          rebate e tie (eventDir u) - rebate e (past e P) (eventDir u) :=
        event_join e (past e P) tie (u :: us)
      simp only [List.head?_cons, Option.map_some, Option.getD_some]
      rw [ht] at h
      linarith

private theorem projected_words (e : Edge k α) (R : Aln k α) :
    (project e R).filterMap Prod.fst = rowWord R e.i ∧
    (project e R).filterMap Prod.snd = rowWord R e.j := by
  induction R with
  | nil => simp [project, rowWord]
  | cons c R ih =>
    rw [project_cons]
    unfold rowWord at *
    cases hi : c e.i <;> cases hj : c e.j <;> simp [hi, hj, ih]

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
    intro e _
    obtain ⟨hi, hj⟩ := projected_words e R
    refine ⟨hi.trans (hr.2 e.i), hj.trans (hr.2 e.j), ?_⟩
    intro u hu
    unfold project at hu
    exact (List.mem_filter.mp hu).2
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

private theorem forced_first (e : Edge k α) (R : Aln k α)
    (w : Row k → List α) (hr : spells R w) (hn : ¬ bothLive e w) :
    first e R = forcedDir e w := by
  obtain ⟨hi, hj⟩ := projected_words e R
  simp only [hr.2] at hi hj
  unfold bothLive at hn
  unfold forcedDir
  rw [first_project, ← hi, ← hj]
  rw [← hi, ← hj] at hn
  clear hr hi hj
  cases hs : project e R with
  | nil => simp [sign]
  | cons u us =>
    have mem : u ∈ project e R := by simp [hs]
    have visible : (u.1.isSome || u.2.isSome) = true := (List.mem_filter.mp mem).2
    rw [hs] at hn
    obtain ⟨a, b⟩ := u
    cases a with
    | none =>
      cases b with
      | none => simp at visible
      | some b =>
        simp only [List.filterMap_cons] at hn ⊢
        have he : (List.filterMap Prod.fst us).isEmpty = true := by
          cases hh : (List.filterMap Prod.fst us).isEmpty
          · simp [hh] at hn
          · rfl
        simp [eventDir, sign, he]
    | some a =>
      cases b with
      | none =>
        simp only [List.filterMap_cons] at hn ⊢
        have he : (List.filterMap Prod.snd us).isEmpty = true := by
          cases hh : (List.filterMap Prod.snd us).isEmpty
          · simp [hh] at hn
          · rfl
        simp [eventDir, sign, he]
      | some b => simp [eventDir, sign]

private theorem sum_map_mono {β : Type} (xs : List β) (f g : β → ℝ)
    (h : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem first_cons (e : Edge k α) (c : Col k α) (R : Aln k α) :
    first e (c :: R) =
      if (c e.i).isSome || (c e.j).isSome then eventDir (c e.i, c e.j) else first e R := by
  rw [first_project, project_cons]
  split
  · rfl
  · rw [first_project]

private def addColumn (c : Col k α) (R : Aln k α) : Aln k α :=
  if ∃ i, (c i).isSome = true then c :: R else R

private theorem addColumn_valid (c : Col k α) {R : Aln k α} (hr : valid R) :
    valid (addColumn c R) := by
  unfold addColumn
  split
  · rename_i hc
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact hr d hd
  · exact hr

private theorem addColumn_word (c : Col k α) (R : Aln k α) (i : Row k) :
    rowWord (addColumn c R) i = (c i).toList ++ rowWord R i := by
  unfold addColumn
  cases h : c i
  · split <;> simp [rowWord, h]
  · rw [ite_eq_left (show ∃ j, (c j).isSome = true from ⟨i, by simp [h]⟩)]
    simp [rowWord, h]

private theorem addColumn_first (e : Edge k α) (c : Col k α) (R : Aln k α) :
    first e (addColumn c R) =
      if (c e.i).isSome || (c e.j).isSome then eventDir (c e.i, c e.j) else first e R := by
  unfold addColumn
  split
  · exact first_cons e c R
  · rename_i h
    have hi : ¬ (c e.i).isSome := fun hi => h ⟨e.i, hi⟩
    have hj : ¬ (c e.j).isSome := fun hj => h ⟨e.j, hj⟩
    simp [hi, hj]

private def emit (mark : Row k → Bool) (w : Row k → List α) : Col k α :=
  fun i => if mark i then (w i).head? else none

private def advance (mark : Row k → Bool) (w : Row k → List α) (i : Row k) : List α :=
  if mark i then (w i).tail else w i

private theorem emit_advance (mark : Row k → Bool) (w : Row k → List α) (i : Row k) :
    (emit mark w i).toList ++ advance mark w i = w i := by
  cases hm : mark i <;> cases hw : w i <;> simp [hm, hw, emit, advance]

private def parallel : Nat → (Row k → List α) → Aln k α
  | 0, _ => []
  | n + 1, w => addColumn (emit (fun _ => true) w) (parallel n (advance (fun _ => true) w))

private theorem parallel_spells (n : Nat) (w : Row k → List α) (h : ∀ i, (w i).length ≤ n) :
    spells (parallel n w) w := by
  induction n generalizing w with
  | zero =>
    refine ⟨by simp [parallel, valid], fun i => ?_⟩
    simpa [parallel, rowWord] using (List.length_eq_zero_iff.mp (Nat.le_zero.mp (h i))).symm
  | succ n ih =>
    have htail : ∀ i, (advance (fun _ => true) w i).length ≤ n := by
      intro i
      obtain h := h i
      cases hw : w i <;> simp_all [advance]
    obtain ⟨hv, hw⟩ := ih _ htail
    refine ⟨addColumn_valid _ hv, fun i => ?_⟩
    rw [parallel, addColumn_word, hw, emit_advance]

private def guideFinish (w : Row k → List α) : Aln k α :=
  parallel (Finset.univ.sup (fun i => (w i).length)) w

private def guided : Aln k α → (Row k → List α) → Aln k α
  | [], w => guideFinish w
  | c :: G, w =>
    let mark := fun i => (c i).isSome
    addColumn (emit mark w) (guided G (advance mark w))

private theorem guided_spells (G : Aln k α) (w : Row k → List α) :
    spells (guided G w) w := by
  induction G generalizing w with
  | nil =>
    apply parallel_spells
    intro i
    exact Finset.le_sup (f := fun j => (w j).length) (Finset.mem_univ i)
  | cons c G ih =>
    obtain ⟨hv, hw⟩ := ih (advance (fun i => (c i).isSome) w)
    refine ⟨addColumn_valid _ hv, fun i => ?_⟩
    rw [guided, addColumn_word, hw, emit_advance]

private theorem guided_first (e : Edge k α) (G : Aln k α) (w : Row k → List α)
    (h : bothLive e w) : first e (guided G w) = first e G := by
  induction G generalizing w with
  | nil =>
    change first e (guideFinish w) = first e []
    unfold guideFinish
    obtain ⟨hi, hj⟩ : ¬ (w e.i).isEmpty ∧ ¬ (w e.j).isEmpty := by simpa [bothLive] using h
    have hpos : 0 < Finset.univ.sup (fun i => (w i).length) := by
      have hi' : 0 < (w e.i).length := by cases hwi : w e.i <;> simp_all
      exact hi'.trans_le (Finset.le_sup (f := fun j => (w j).length) (Finset.mem_univ e.i))
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hn, parallel, addColumn_first, first_project e []]
    cases hwi : w e.i <;> cases hwj : w e.j <;>
      simp_all [emit, project, eventDir, sign]
  | cons c G ih =>
    rw [guided, addColumn_first, first_cons]
    obtain ⟨hi, hj⟩ : ¬ (w e.i).isEmpty ∧ ¬ (w e.j).isEmpty := by simpa [bothLive] using h
    have hci : (emit (fun i => (c i).isSome) w e.i).isSome = (c e.i).isSome := by
      cases hc : c e.i <;> cases hw : w e.i <;> simp_all [emit]
    have hcj : (emit (fun i => (c i).isSome) w e.j).isSome = (c e.j).isSome := by
      cases hc : c e.j <;> cases hw : w e.j <;> simp_all [emit]
    rw [hci, hcj]
    split
    · simp only [eventDir, hci, hcj]
    · rename_i hn
      have ci : (c e.i).isSome = false := by
        cases hc : c e.i <;> simp_all
      have cj : (c e.j).isSome = false := by
        cases hc : c e.j <;> simp_all
      apply ih
      simpa [bothLive, advance, ci, cj] using h

theorem free_witness (E : List (Edge k α)) (_P Q : Aln k α) (w : Row k → List α) :
    ∃ R, spells R w ∧ ∀ e ∈ E, first e R = if bothLive e w then past e Q else forcedDir e w := by
  refine ⟨guided Q.reverse w, guided_spells _ _, fun e _ => ?_⟩
  by_cases h : bothLive e w
  · rw [ite_eq_left h, guided_first e Q.reverse w h]
    simp [first]
  · rw [ite_eq_right h]
    exact forced_first e _ w (guided_spells _ _) h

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
    apply add_le_add_right
    unfold freeGain
    apply sum_map_mono
    intro e _
    by_cases h : bothLive e w
    · rw [ite_eq_left h]
      exact orientation_max e (past e P) (past e Q) (first e R)
    · rw [ite_eq_right h, forced_first e R w hR h]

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

private theorem supported_tail {side : Finset (Row k)} {c : Col k α} {A : Aln k α}
    (h : supported side (c :: A)) : supported side A :=
  ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx),
   fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩

private theorem supported_gap {side : Finset (Row k)} {A : Aln k α} {c : Col k α}
    (h : supported side A) (hc : c ∈ A) (i : Row k) (hi : i ∉ side) : c i = none := by
  cases hci : c i with
  | none => rfl
  | some _ => exact False.elim (hi (h.2 c hc i (by simp [hci])))

private theorem supported_empty_word {side : Finset (Row k)} {A : Aln k α}
    (h : supported side A) (i : Row k) (hi : i ∉ side) : rowWord A i = [] := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    have hc := supported_gap h (by simp : c ∈ c :: A) i hi
    simpa [rowWord, hc] using ih (supported_tail h)

private theorem word_cons (c : Col k α) (A : Aln k α) (i : Row k) :
    rowWord (c :: A) i = (c i).toList ++ rowWord A i := by
  cases h : c i <;> simp [rowWord, h]

private theorem merge_spells {side : Finset (Row k)} {A B R : Aln k α}
    (hm : Merge A B R) (ha : supported side A) (hb : supported sideᶜ B) :
    spells R (suffixWords A B) := by
  induction hm with
  | nil => simp [spells, valid, suffixWords, rowWord]
  | @fromLeft a b r x _ ih =>
    obtain ⟨hv, hw⟩ := ih (supported_tail ha) hb
    refine ⟨?_, fun i => ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ha.1 c (by simp)
      · exact hv c hc
    · simp [word_cons, hw, suffixWords, List.append_assoc]
  | @fromRight a b r y _ ih =>
    obtain ⟨hv, hw⟩ := ih ha (supported_tail hb)
    refine ⟨?_, fun i => ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hb.1 c (by simp)
      · exact hv c hc
    · rw [word_cons, hw]
      unfold suffixWords
      rw [word_cons]
      by_cases hi : i ∈ side
      · simp [supported_gap hb (by simp : y ∈ y :: b) i (by simpa)]
      · simp [supported_empty_word ha i hi]
  | @together a b r x y _ ih =>
    obtain ⟨hv, hw⟩ := ih (supported_tail ha) (supported_tail hb)
    refine ⟨?_, fun i => ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · obtain ⟨j, hj⟩ := ha.1 x (by simp)
        exact ⟨j, by cases hx : x j <;> simp_all [unite]⟩
      · exact hv c hc
    · rw [word_cons, hw]
      unfold suffixWords
      rw [word_cons, word_cons]
      by_cases hi : i ∈ side
      · have hy := supported_gap hb (by simp : y ∈ y :: b) i (by simpa)
        cases hx : x i <;> simp [unite, hx, hy]
      · have hx := supported_gap ha (by simp : x ∈ x :: a) i hi
        simp [unite, hx, supported_empty_word (supported_tail ha) i hi]

private def rowSet (c : Col k α) : Finset (Row k) :=
  Finset.univ.filter fun i => (c i).isSome

private theorem mem_rowSet (c : Col k α) (i : Row k) :
    i ∈ rowSet c ↔ (c i).isSome = true := by simp [rowSet]

private theorem mem_firstBlocks (A : Aln k α) (seen : Finset (Row k)) (i : Row k) :
    i ∈ unionGroups (firstBlocks seen A) ↔ i ∉ seen ∧ (rowWord A i).isEmpty = false := by
  induction A generalizing seen with
  | nil => simp [unionGroups, firstBlocks, rowWord]
  | cons c A ih =>
    let g := rowSet c \ seen
    have hg : i ∈ g ↔ (c i).isSome = true ∧ i ∉ seen := by simp [g, mem_rowSet]
    change i ∈ unionGroups (if g = ∅ then firstBlocks (seen ∪ g) A
      else g :: firstBlocks (seen ∪ g) A) ↔ _
    split
    · rename_i h
      rw [ih, h, Finset.union_empty]
      have hn : ¬ ((c i).isSome = true ∧ i ∉ seen) := by rw [← hg, h]; simp
      cases hc : c i with
      | none => simp [rowWord, hc]
      | some a =>
        have hs : i ∈ seen := by by_contra ht; exact hn ⟨by simp [hc], ht⟩
        simp [hs]
    · simp only [unionGroups, List.foldr_cons, Finset.mem_union]
      change i ∈ g ∨ i ∈ unionGroups (firstBlocks (seen ∪ g) A) ↔ _
      rw [ih]
      simp only [Finset.mem_union, hg]
      cases hc : c i <;> simp [rowWord, hc]

private theorem firstBlocks_front (c : Col k α) (A : Aln k α) (seen : Finset (Row k)) :
    let a := rowSet c \ seen
    firstBlocks seen (c :: A) =
      if a = ∅ then firstBlocks (seen ∪ a) A else a :: firstBlocks (seen ∪ a) A :=
  rfl

private theorem unionGroups_front (c : Col k α) (A : Aln k α) (seen : Finset (Row k)) :
    let a := rowSet c \ seen
    unionGroups (firstBlocks seen (c :: A)) =
      a ∪ unionGroups (firstBlocks (seen ∪ a) A) := by
  dsimp
  rw [firstBlocks_front]
  split
  · rename_i h
    simp only [h, Finset.empty_union]
  · rfl

private theorem front_disjoint (c : Col k α) (A : Aln k α) (seen : Finset (Row k)) :
    let a := rowSet c \ seen
    Disjoint a (unionGroups (firstBlocks (seen ∪ a) A)) := by
  dsimp
  rw [Finset.disjoint_left]
  intro i hi ht
  exact ((mem_firstBlocks A _ i).mp ht).1 (Finset.mem_union_right _ hi)

private theorem front_mark (c : Col k α) (A : Aln k α) (seen : Finset (Row k))
    (i : Row k) (hi : i ∈ unionGroups (firstBlocks seen (c :: A))) :
    (c i).isSome = true ↔ i ∈ rowSet c \ seen := by
  have unseen := ((mem_firstBlocks (c :: A) seen i).mp hi).1
  simp [Finset.mem_sdiff, mem_rowSet, unseen]

private def activeGain (E : List (Edge k α)) (P Q : Aln k α)
    (a b : Finset (Row k)) (R : Aln k α) : ℝ :=
  (E.map fun e => if e.i ∈ a ∧ e.j ∈ b then gain e P Q (first e R) else 0).sum

private theorem gain_tie (e : Edge k α) (P Q : Aln k α) : gain e P Q tie = 0 := by
  have h (s : Dir) : rebate e s tie = 0 := by cases s <;> simp [rebate, price]
  simp [gain, h]

set_option maxHeartbeats 1600000 in
private theorem live_step (E : List (Edge k α)) (P Q : Aln k α)
    (a aa b bb : Finset (Row k)) (c : Col k α) (R : Aln k α)
    (ha : Disjoint a aa) (hb : Disjoint b bb)
    (hi : ∀ e ∈ E, e.i ∈ a ∪ aa → ((c e.i).isSome = true ↔ e.i ∈ a))
    (hj : ∀ e ∈ E, e.j ∈ b ∪ bb → ((c e.j).isSome = true ↔ e.j ∈ b)) :
    activeGain E P Q (a ∪ aa) (b ∪ bb) (c :: R) =
      blockPay E P Q a bb left + blockPay E P Q aa b right + activeGain E P Q aa bb R := by
  induction E with
  | nil => simp [activeGain, blockPay]
  | cons e E ih =>
    have hleft := hi e (by simp)
    have hright := hj e (by simp)
    have tail := ih (fun e he => hi e (by simp [he])) (fun e he => hj e (by simp [he]))
    simp only [activeGain, blockPay, List.map_cons, List.sum_cons] at tail ⊢
    have hhead :
        (if e.i ∈ a ∪ aa ∧ e.j ∈ b ∪ bb then gain e P Q (first e (c :: R)) else 0) =
          (if e.i ∈ a ∧ e.j ∈ bb then gain e P Q left else 0) +
          (if e.i ∈ aa ∧ e.j ∈ b then gain e P Q right else 0) +
          (if e.i ∈ aa ∧ e.j ∈ bb then gain e P Q (first e R) else 0) := by
      have ha' := (Finset.disjoint_left.mp ha) (a := e.i)
      have hb' := (Finset.disjoint_left.mp hb) (a := e.j)
      by_cases hil : e.i ∈ a <;> by_cases hir : e.i ∈ aa <;>
        by_cases hjl : e.j ∈ b <;> by_cases hjr : e.j ∈ bb <;>
        cases hci : (c e.i).isSome <;> cases hcj : (c e.j).isSome <;>
        simp_all [first_cons, eventDir, sign, gain_tie]
    linarith

@[simp] private theorem blockPay_empty_left (E : List (Edge k α)) (P Q : Aln k α)
    (b : Finset (Row k)) (d : Dir) : blockPay E P Q ∅ b d = 0 := by simp [blockPay]

@[simp] private theorem blockPay_empty_right (E : List (Edge k α)) (P Q : Aln k α)
    (a : Finset (Row k)) (d : Dir) : blockPay E P Q a ∅ d = 0 := by simp [blockPay]

private theorem grid_ge_left (E : List (Edge k α)) (P Q : Aln k α)
    (a : Finset (Row k)) (as bs : List (Finset (Row k))) :
    blockPay E P Q a (unionGroups bs) left + grid E P Q as bs ≤ grid E P Q (a :: as) bs := by
  cases bs with
  | nil => cases as <;> simp [grid, unionGroups]
  | cons b bs =>
    rw [grid]
    exact le_max_left _ _

private theorem grid_ge_right (E : List (Edge k α)) (P Q : Aln k α)
    (b : Finset (Row k)) (as bs : List (Finset (Row k))) :
    blockPay E P Q (unionGroups as) b right + grid E P Q as bs ≤ grid E P Q as (b :: bs) := by
  cases as with
  | nil => simp [grid, unionGroups]
  | cons a as =>
    rw [grid]
    exact le_trans (le_max_left _ _) (le_max_right _ _)

private def addGroup (a : Finset (Row k)) (as : List (Finset (Row k))) :
    List (Finset (Row k)) := if a = ∅ then as else a :: as

private theorem union_addGroup (a : Finset (Row k)) (as : List (Finset (Row k))) :
    unionGroups (addGroup a as) = a ∪ unionGroups as := by
  by_cases h : a = ∅ <;> simp [addGroup, h, unionGroups]

private theorem grid_front (E : List (Edge k α)) (P Q : Aln k α)
    (a b : Finset (Row k)) (as bs : List (Finset (Row k))) :
    grid E P Q (addGroup a as) (addGroup b bs) =
      max (blockPay E P Q a (unionGroups (addGroup b bs)) left +
        grid E P Q as (addGroup b bs))
      (max (blockPay E P Q (unionGroups (addGroup a as)) b right +
          grid E P Q (addGroup a as) bs)
        (blockPay E P Q a (unionGroups bs) left +
          blockPay E P Q (unionGroups as) b right + grid E P Q as bs)) := by
  by_cases ha : a = ∅ <;> by_cases hb : b = ∅
  · subst a b
    simp [addGroup]
  · subst a
    have h := grid_ge_right E P Q b as bs
    simp [addGroup, hb, max_eq_left h]
  · subst b
    have h := grid_ge_left E P Q a as bs
    simpa [addGroup, ha] using h
  · simp only [addGroup, ha, hb, ite_false, unionGroups, List.foldr_cons]
    rw [grid]
    rfl

private def profileLive (E : List (Edge k α)) (P Q A B : Aln k α)
    (sa sb : Finset (Row k)) (R : Aln k α) : ℝ :=
  activeGain E P Q (unionGroups (firstBlocks sa A)) (unionGroups (firstBlocks sb B)) R

private theorem profile_left (E : List (Edge k α)) (P Q A B R : Aln k α)
    (sa sb side : Finset (Row k)) (x : Col k α)
    (ha : supported side (x :: A)) (hc : ∀ e ∈ E, e.i ∈ side ∧ e.j ∉ side) :
    let a := rowSet x \ sa
    profileLive E P Q (x :: A) B sa sb (x :: R) =
      blockPay E P Q a (unionGroups (firstBlocks sb B)) left +
        profileLive E P Q A B (sa ∪ a) sb R := by
  let a := rowSet x \ sa
  let aa := unionGroups (firstBlocks (sa ∪ a) A)
  let bb := unionGroups (firstBlocks sb B)
  change profileLive E P Q (x :: A) B sa sb (x :: R) = _
  unfold profileLive
  rw [unionGroups_front]
  have h := live_step E P Q a aa ∅ bb x R (front_disjoint x A sa) (by simp)
    (fun e _ hi => front_mark x A sa e.i (by rw [unionGroups_front]; exact hi))
    (fun e he _ => by simp [supported_gap (c := x) ha (by simp) e.j (hc e he).2])
  simpa only [Finset.empty_union, blockPay_empty_right, add_zero] using h

private theorem profile_right (E : List (Edge k α)) (P Q A B R : Aln k α)
    (sa sb side : Finset (Row k)) (y : Col k α)
    (hb : supported sideᶜ (y :: B)) (hc : ∀ e ∈ E, e.i ∈ side ∧ e.j ∉ side) :
    let b := rowSet y \ sb
    profileLive E P Q A (y :: B) sa sb (y :: R) =
      blockPay E P Q (unionGroups (firstBlocks sa A)) b right +
        profileLive E P Q A B sa (sb ∪ b) R := by
  let b := rowSet y \ sb
  let aa := unionGroups (firstBlocks sa A)
  let bb := unionGroups (firstBlocks (sb ∪ b) B)
  change profileLive E P Q A (y :: B) sa sb (y :: R) = _
  unfold profileLive
  rw [unionGroups_front]
  have h := live_step E P Q ∅ aa b bb y R (by simp) (front_disjoint y B sb)
    (fun e he _ => by simp [supported_gap (c := y) hb (by simp) e.i (by simpa using (hc e he).1)])
    (fun e _ hj => front_mark y B sb e.j (by rw [unionGroups_front]; exact hj))
  simpa only [Finset.empty_union, blockPay_empty_left, zero_add] using h

private theorem profile_both (E : List (Edge k α)) (P Q A B R : Aln k α)
    (sa sb side : Finset (Row k)) (x y : Col k α)
    (ha : supported side (x :: A)) (hb : supported sideᶜ (y :: B))
    (hc : ∀ e ∈ E, e.i ∈ side ∧ e.j ∉ side) :
    let a := rowSet x \ sa
    let b := rowSet y \ sb
    profileLive E P Q (x :: A) (y :: B) sa sb (unite x y :: R) =
      blockPay E P Q a (unionGroups (firstBlocks (sb ∪ b) B)) left +
      blockPay E P Q (unionGroups (firstBlocks (sa ∪ a) A)) b right +
      profileLive E P Q A B (sa ∪ a) (sb ∪ b) R := by
  let a := rowSet x \ sa
  let b := rowSet y \ sb
  let aa := unionGroups (firstBlocks (sa ∪ a) A)
  let bb := unionGroups (firstBlocks (sb ∪ b) B)
  change profileLive E P Q (x :: A) (y :: B) sa sb (unite x y :: R) = _
  unfold profileLive
  rw [unionGroups_front, unionGroups_front]
  apply live_step E P Q a aa b bb _ R (front_disjoint x A sa) (front_disjoint y B sb)
  · intro e he hi
    have hy := supported_gap (c := y) hb (by simp) e.i (by simpa using (hc e he).1)
    have hx := front_mark x A sa e.i (by rw [unionGroups_front]; exact hi)
    change (unite x y e.i).isSome = true ↔ e.i ∈ rowSet x \ sa
    simpa [unite, hy] using hx
  · intro e he hj
    have hx := supported_gap (c := x) ha (by simp) e.j (hc e he).2
    have hy := front_mark y B sb e.j (by rw [unionGroups_front]; exact hj)
    change (unite x y e.j).isSome = true ↔ e.j ∈ rowSet y \ sb
    simpa [unite, hx] using hy

private theorem merge_append (A B : Aln k α) : Merge A B (A ++ B) := by
  induction A with
  | nil =>
    induction B with
    | nil => exact Merge.nil
    | cons y B ih => exact Merge.fromRight ih
  | cons x A ih => exact Merge.fromLeft ih

@[simp] private theorem activeGain_empty_left (E : List (Edge k α)) (P Q R : Aln k α)
    (b : Finset (Row k)) : activeGain E P Q ∅ b R = 0 := by simp [activeGain]

@[simp] private theorem activeGain_empty_right (E : List (Edge k α)) (P Q R : Aln k α)
    (a : Finset (Row k)) : activeGain E P Q a ∅ R = 0 := by simp [activeGain]

private theorem profile_live_max (E : List (Edge k α)) (P Q A B : Aln k α)
    (sa sb side : Finset (Row k)) (ha : supported side A) (hb : supported sideᶜ B)
    (hc : ∀ e ∈ E, e.i ∈ side ∧ e.j ∉ side) :
    IsGreatest {z | ∃ R, Merge A B R ∧ z = profileLive E P Q A B sa sb R}
      (grid E P Q (firstBlocks sa A) (firstBlocks sb B)) := by
  cases hAo : A with
  | nil =>
    constructor
    · exact ⟨B, merge_append [] B, by simp [grid, firstBlocks, profileLive, unionGroups]⟩
    · rintro z ⟨R, _, rfl⟩
      simp [grid, firstBlocks, profileLive, unionGroups]
  | cons x A =>
    cases hBo : B with
    | nil =>
      have hgrid (as : List (Finset (Row k))) : grid E P Q as [] = 0 := by
        cases as <;> simp [grid]
      constructor
      · refine ⟨(x :: A) ++ [], merge_append _ [], ?_⟩
        simp [hgrid, firstBlocks, profileLive, unionGroups]
      · rintro z ⟨R, _, rfl⟩
        simp [hgrid, firstBlocks, profileLive, unionGroups]
    | cons y B =>
      have hax : supported side (x :: A) := by simpa [hAo] using ha
      have hby : supported sideᶜ (y :: B) := by simpa [hBo] using hb
      let a := rowSet x \ sa
      let b := rowSet y \ sb
      let as := firstBlocks (sa ∪ a) A
      let bs := firstBlocks (sb ∪ b) B
      have hA : firstBlocks sa (x :: A) = addGroup a as := firstBlocks_front x A sa
      have hB : firstBlocks sb (y :: B) = addGroup b bs := firstBlocks_front y B sb
      let l := blockPay E P Q a (unionGroups (firstBlocks sb (y :: B))) left + grid E P Q as (firstBlocks sb (y :: B))
      let r := blockPay E P Q (unionGroups (firstBlocks sa (x :: A))) b right + grid E P Q (firstBlocks sa (x :: A)) bs
      let d := blockPay E P Q a (unionGroups bs) left + blockPay E P Q (unionGroups as) b right + grid E P Q as bs
      have expand : grid E P Q (firstBlocks sa (x :: A)) (firstBlocks sb (y :: B)) = max l (max r d) := by
        have h := grid_front E P Q a b as bs
        rw [← hA, ← hB] at h
        exact h
      have hL := profile_live_max E P Q A (y :: B) (sa ∪ a) sb side (supported_tail hax) hby hc
      have hR := profile_live_max E P Q (x :: A) B sa (sb ∪ b) side hax (supported_tail hby) hc
      have hD := profile_live_max E P Q A B (sa ∪ a) (sb ∪ b) side (supported_tail hax) (supported_tail hby) hc
      rw [expand]
      constructor
      · rcases le_total (max r d) l with hl | hrd
        · rw [max_eq_left hl]
          obtain ⟨R, hmerge, hscore⟩ := hL.1
          refine ⟨x :: R, Merge.fromLeft hmerge, ?_⟩
          rw [profile_left E P Q A (y :: B) R sa sb side x hax hc, ← hscore]
        · rw [max_eq_right hrd]
          rcases le_total d r with hr | hd
          · rw [max_eq_left hr]
            obtain ⟨R, hmerge, hscore⟩ := hR.1
            refine ⟨y :: R, Merge.fromRight hmerge, ?_⟩
            rw [profile_right E P Q (x :: A) B R sa sb side y hby hc, ← hscore]
          · rw [max_eq_right hd]
            obtain ⟨R, hmerge, hscore⟩ := hD.1
            refine ⟨unite x y :: R, Merge.together hmerge, ?_⟩
            rw [profile_both E P Q A B R sa sb side x y hax hby hc, ← hscore]
      · rintro z ⟨R, hmerge, rfl⟩
        cases hmerge with
        | fromLeft h =>
          rw [profile_left E P Q _ _ _ sa sb side x hax hc]
          exact (add_le_add_right (hL.2 ⟨_, h, rfl⟩) _).trans (le_max_left _ _)
        | fromRight h =>
          rw [profile_right E P Q _ _ _ sa sb side y hby hc]
          exact (add_le_add_right (hR.2 ⟨_, h, rfl⟩) _).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        | together h =>
          rw [profile_both E P Q _ _ _ sa sb side x y hax hby hc]
          exact (add_le_add_right (hD.2 ⟨_, h, rfl⟩) _).trans
            ((le_max_right _ _).trans (le_max_right _ _))
termination_by A.length + B.length
decreasing_by all_goals simp_wf <;> simp_all <;> omega

theorem profile_max (E : List (Edge k α)) (P Q A B : Aln k α) (side : Finset (Row k))
    (ha : supported side A) (hb : supported sideᶜ B) (hc : ∀ e ∈ E, e.i ∈ side ∧ e.j ∉ side) :
    IsGreatest (fullDiffs E P Q (Merge A B))
      (score E P - score E Q + profileGain E P Q A B) := by
  let w := suffixWords A B
  let forced := fun e : Edge k α => if bothLive e w then 0 else gain e P Q (forcedDir e w)
  have eval (R : Aln k α) (hmerge : Merge A B R) :
      score E (P ++ R) - score E (Q ++ R) =
        score E P - score E Q + (E.map forced).sum + profileLive E P Q A B ∅ ∅ R := by
    rw [difference]
    have hspell : spells R w := merge_spells hmerge ha hb
    have edge (e : Edge k α) (he : e ∈ E) :
        gain e P Q (first e R) = forced e +
          if e.i ∈ unionGroups (firstBlocks ∅ A) ∧ e.j ∈ unionGroups (firstBlocks ∅ B)
          then gain e P Q (first e R) else 0 := by
      have hi := supported_empty_word hb e.i (by simpa using (hc e he).1)
      have hj := supported_empty_word ha e.j (hc e he).2
      have live : bothLive e w ↔
          e.i ∈ unionGroups (firstBlocks ∅ A) ∧ e.j ∈ unionGroups (firstBlocks ∅ B) := by
        simp [bothLive, w, suffixWords, hi, hj, mem_firstBlocks]
      by_cases h : bothLive e w
      · simp [forced, h, live.mp h]
      · simp [forced, h, mt live.mpr h, forced_first e R w hspell h]
    have split :
        (E.map fun e => gain e P Q (first e R)).sum =
          (E.map forced).sum + profileLive E P Q A B ∅ ∅ R := by
      clear hc
      induction E with
      | nil => simp [profileLive, activeGain]
      | cons e es ih =>
        have head := edge e (by simp)
        have tail := ih (fun f hf => edge f (by simp [hf]))
        simp only [profileLive, activeGain, List.map_cons, List.sum_cons] at tail ⊢
        linarith
    linarith
  have h := profile_live_max E P Q A B ∅ ∅ side ha hb hc
  have goal_value : score E P - score E Q + profileGain E P Q A B =
      score E P - score E Q + (E.map forced).sum + grid E P Q (firstBlocks ∅ A) (firstBlocks ∅ B) := by
    dsimp [profileGain, forced, w]
    ring
  rw [goal_value]
  constructor
  · obtain ⟨R, hm, hvalue⟩ := h.1
    exact ⟨R, hm, by rw [eval R hm, ← hvalue]⟩
  · rintro z ⟨R, hm, rfl⟩
    rw [eval R hm]
    exact add_le_add_right (h.2 ⟨R, hm, rfl⟩) _

theorem profile_iff (E : List (Edge k α)) (P Q A B : Aln k α) (side : Finset (Row k))
    (ha : supported side A) (hb : supported sideᶜ B) (hc : ∀ e ∈ E, e.i ∈ side ∧ e.j ∉ side) :
    (∀ R, Merge A B R → score E (P++R) ≤ score E (Q++R)) ↔
      score E P - score E Q + profileGain E P Q A B ≤ 0 := by
  exact dominance_iff E P Q _ _ (profile_max E P Q A B side ha hb hc)

theorem profile_le_free (E : List (Edge k α)) (P Q A B : Aln k α) (side : Finset (Row k))
    (ha : supported side A) (hb : supported sideᶜ B) (hc : ∀ e ∈ E, e.i ∈ side ∧ e.j ∉ side) :
    profileGain E P Q A B ≤ freeGain E P Q (suffixWords A B) := by
  obtain ⟨R,hm,he⟩ := (profile_max E P Q A B side ha hb hc).1
  have hs : spells R (suffixWords A B) := merge_spells hm ha hb
  have bound := (free_max E P Q (suffixWords A B)).2 ⟨R,hs,rfl⟩
  linarith

private theorem sum_map_flatMap {β γ : Type} (xs : List β) (f : γ → ℝ) (g : β → List γ) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem copies_sum (m : Nat) (f : Edge (4 * m) Unit → ℝ) (v : ℝ)
    (h : ∀ i j : Fin m,
      f (copyEdge m i j 0 2 (by decide)) + f (copyEdge m i j 0 3 (by decide)) +
        f (copyEdge m i j 1 2 (by decide)) + f (copyEdge m i j 1 3 (by decide)) = v) :
    ((copies m).map f).sum = (m : ℝ) ^ 2 * v := by
  simp_rw [copies, sum_map_flatMap]
  have four (i j : Fin m) :
      ([copyEdge m i j 0 2 (by decide), copyEdge m i j 0 3 (by decide),
        copyEdge m i j 1 2 (by decide), copyEdge m i j 1 3 (by decide)].map f).sum = v := by
    simpa [add_assoc] using h i j
  simp_rw [four]
  simp only [List.map_const', List.length_finRange, List.sum_replicate, nsmul_eq_mul]
  ring

private theorem typeCol_copy (m : Nat) (ts : List Nat) (i : Fin m) (s : Fin 4) :
    typeCol m ts (copyRow m i s) = if s.val ∈ ts then some () else none := by
  simp [typeCol, copyRow_type]

private theorem singleton_firstBlock (c : Col k α) (h : rowSet c ≠ ∅) :
    firstBlocks ∅ [c] = [rowSet c] := by
  rw [firstBlocks_front]
  simp [h, firstBlocks]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2400000 in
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
  let c := typeCol m
  let E := copies m
  let P := ([c [0], c [2], c [3], c [1]] : Aln (4*m) Unit)
  let Q := ([c [2], c [0], c [1], c [3]] : Aln (4*m) Unit)
  let A := [c [0,1]]
  let B := [c [2,3]]
  change Merge [c [0], c [1]] [c [2], c [3]] P ∧
    Merge [c [0], c [1]] [c [2], c [3]] Q ∧ score E P = 8 * (m : ℝ) ^ 2 ∧
    score E Q = score E P ∧ freeGain E P Q (suffixWords A B) = 2 * (m : ℝ) ^ 2 ∧
    profileGain E P Q A B = 0
  have hp := copies_sum m (fun e => run e tie (project e P)) 8 (by
    intro i j
    norm_num [P, c, copyEdge, project, typeCol_copy, run, eventDir, sign, price])
  have hq := copies_sum m (fun e => run e tie (project e Q)) 8 (by
    intro i j
    norm_num [Q, c, copyEdge, project, typeCol_copy, run, eventDir, sign, price])
  refine ⟨Merge.fromLeft (Merge.fromRight (Merge.fromRight (Merge.fromLeft Merge.nil))),
    Merge.fromRight (Merge.fromLeft (Merge.fromLeft (Merge.fromRight Merge.nil))),
    by simpa [score, E, mul_comm] using hp, hq.trans hp.symm, ?_, ?_⟩
  · have hf := copies_sum m (fun e => gain e P Q
        (if bothLive e (suffixWords A B) then past e Q else forcedDir e (suffixWords A B))) 2 (by
      intro i j
      norm_num [P, Q, A, B, c, copyEdge, typeCol_copy, suffixWords, rowWord, bothLive,
        gain, past, lastRank, sign, rebate, price])
    simpa [freeGain, E, mul_comm] using hf
  · have ha : rowSet (c [0,1]) ≠ ∅ := by
      intro h
      have hx : copyRow m ⟨0,hm⟩ 0 ∈ rowSet (c [0,1]) := by
        norm_num [mem_rowSet, c, typeCol_copy]
      simp [h] at hx
    have hb : rowSet (c [2,3]) ≠ ∅ := by
      intro h
      have hx : copyRow m ⟨0,hm⟩ 2 ∈ rowSet (c [2,3]) := by
        norm_num [mem_rowSet, c, typeCol_copy]
      simp [h] at hx
    have hforced := copies_sum m (fun e => if bothLive e (suffixWords A B)
        then 0 else gain e P Q (forcedDir e (suffixWords A B))) 0 (by
      intro i j
      norm_num [A, B, c, copyEdge, typeCol_copy, suffixWords, rowWord, bothLive])
    have hp (d : Dir) : blockPay E P Q (rowSet (c [0,1])) (rowSet (c [2,3])) d = 0 := by
      have hpay := copies_sum m (fun e => if e.i ∈ rowSet (c [0,1]) ∧ e.j ∈ rowSet (c [2,3])
          then gain e P Q d else 0) 0 (by
        intro i j
        cases d <;> norm_num [mem_rowSet, P, Q, c, copyEdge, typeCol_copy, gain, past, lastRank,
          sign, rebate, price])
      simpa [blockPay, E] using hpay
    unfold profileGain
    change _ + grid E P Q (firstBlocks ∅ [c [0,1]]) (firstBlocks ∅ [c [2,3]]) = 0
    rw [singleton_firstBlock _ ha, singleton_firstBlock _ hb, grid]
    simp [hforced, E, unionGroups, grid, hp]

end SharpDominance
