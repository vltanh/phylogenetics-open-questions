module

public import AnnotatedWSP.Projection

@[expose] public section

namespace AnnotatedWSP

private inductive QueryPrefix : ℕ → ℕ → Mode → List Step → Prop where
  | empty : QueryPrefix 0 0 .diagonal []
  | append {j k : ℕ} {prev : Mode} {xs : List Step} (h : QueryPrefix j k prev xs)
      (d : ℕ) (mode : Mode) :
      QueryPrefix (j+1) (k+d+(Mode.step mode).profileAdvance) mode
        (xs ++ List.replicate d .profile ++ [Mode.step mode])

private theorem prefix_width {j k : ℕ} {mode : Mode} {xs : List Step}
    (h : QueryPrefix j k mode xs) : Step.profileWidth xs = k ∧ Step.queryWidth xs = j := by
  induction h with
  | empty => exact ⟨rfl,rfl⟩
  | append _ d mode ih =>
    rw [profileWidth_append, profileWidth_append, profileWidth_run, ih.1,
      queryWidth_append, queryWidth_append, queryWidth_run, ih.2, Nat.add_zero]
    cases mode <;> exact ⟨rfl,rfl⟩

private theorem prefix_diag_positive {j i : ℕ} {mode : Mode} {xs : List Step}
    (h : QueryPrefix (j+1) i mode xs) : ¬ (i = 0 ∧ mode = .diagonal) := by
  cases h with
  | append _ d mode =>
    cases mode <;> simp [Mode.step,Step.profileAdvance]

private theorem prefix_lastEvent (row : Row) {j k : ℕ} {mode : Mode} {xs : List Step}
    (h : QueryPrefix j k mode xs) :
    lastEventFrom row xs 0 none = priorQueryEvent row k mode := by
  cases h with
  | empty => rfl
  | @append j' k' previous ts hp d =>
    have hw := (prefix_width hp).1
    rw [lastEventFrom_append, profileWidth_append, hw, profileWidth_run, Nat.zero_add]
    cases mode with
    | query => rfl
    | diagonal =>
      by_cases ho : row.occupied (k'+d+1) = true <;>
        simp [lastEventFrom, Mode.step, Step.profileAdvance, rowEvent, priorQueryEvent, ho]

private theorem tail_score {r : ℕ} (rows : Fin r → Row) {j k : ℕ}
    {mode : Mode} {xs : List Step} (h : QueryPrefix j k mode xs) (d : ℕ) :
    crossScore rows (xs ++ List.replicate d .profile) =
      crossScore rows xs + runCost rows k (k+d) j := by
  unfold crossScore
  rw [profile_run_cost rows k (k+d) j mode (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [rowScoreFrom_append, (prefix_width h).1, (prefix_width h).2, Nat.zero_add, Nat.zero_add,
    Nat.add_sub_cancel_left, prefix_lastEvent _ h]

private theorem step_score {r : ℕ} (rows : Fin r → Row) {j k : ℕ}
    {prev : Mode} {xs : List Step} (h : QueryPrefix j k prev xs) (d : ℕ) (mode : Mode) :
    crossScore rows (xs ++ List.replicate d .profile ++ [Mode.step mode]) =
      crossScore rows xs + runCost rows k (k+d) j + nextCost rows k (k+d) j prev mode := by
  rw [← tail_score rows h d, final_query_step_cost rows k (k+d) j prev mode (by omega)]
  unfold crossScore
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hp := prefix_width h
  have hki : k ≤ k+d := by omega
  rw [rowScoreFrom_append, lastEventFrom_append, profileWidth_append, queryWidth_append,
    profileWidth_run, queryWidth_run, hp.1, hp.2, Nat.zero_add, Nat.zero_add, Nat.add_zero,
    prefix_lastEvent _ h]
  have hr := lastEventFrom_run (rows t) k (k+d) prev hki
  rw [Nat.add_sub_cancel_left] at hr
  simp only [Nat.zero_add, hr]
  cases mode <;> rfl

private theorem path_has_tail (path : List Step) :
    ∃ (j k d : ℕ) (prev : Mode) (xs : List Step),
      QueryPrefix j k prev xs ∧ path = xs ++ List.replicate d .profile := by
  induction path using List.reverseRecOn with
  | nil => exact ⟨0,0,0,.diagonal,[],.empty,rfl⟩
  | append_singleton path step ih =>
    obtain ⟨j,k,d,prev,xs,hp,he⟩ := ih
    subst path
    cases step with
    | profile =>
      exact ⟨j,k,d+1,prev,xs,hp,by simp [List.replicate_add,List.append_assoc]⟩
    | query =>
      exact ⟨j+1,k+d,0,.query,_,hp.append d .query,by simp [Mode.step]⟩
    | diagonal =>
      exact ⟨j+1,k+d+1,0,.diagonal,_,hp.append d .diagonal,by simp [Mode.step]⟩

private theorem listMax_spec (first : ℚ) (rest : List ℚ) :
    rest.foldl max first ∈ first :: rest ∧
      ∀ z ∈ first :: rest, z ≤ rest.foldl max first := by
  induction rest generalizing first with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    obtain ⟨hm,hu⟩ := ih (max first x)
    constructor
    · rcases List.mem_cons.mp hm with he | he
      · rcases max_choice first x with e | e
        · exact List.mem_cons.mpr (Or.inl (he.trans e))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (he.trans e))))
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr he)))
    · intro z hz
      rcases List.mem_cons.mp hz with he | he
      · simpa only [he] using (le_max_left first x).trans (hu _ (by simp))
      rcases List.mem_cons.mp he with he | he
      · simpa only [he] using (le_max_right first x).trans (hu _ (by simp))
      · exact hu _ (by simp [he])

private theorem maxScore_mem {xs : List ℚ} {v : ℚ} (h : maxScore xs = some v) : v ∈ xs := by
  cases xs with
  | nil => contradiction
  | cons first rest =>
    have he : rest.foldl max first = v := Option.some.inj h
    rw [← he]
    exact (listMax_spec first rest).1

private theorem maxScore_bound {xs : List ℚ} {v : ℚ} (h : v ∈ xs) :
    ∃ best, maxScore xs = some best ∧ v ≤ best := by
  cases xs with
  | nil => exact (List.not_mem_nil h).elim
  | cons first rest =>
    exact ⟨rest.foldl max first,rfl,(listMax_spec first rest).2 v h⟩

private theorem mem_modes (mode : Mode) : mode ∈ modes := by
  cases mode <;> simp [modes]

private theorem layerCandidate_mem {r : ℕ} (rows : Fin r → Row) (j b : ℕ) (next : Mode) (score : ℚ) :
    score ∈ layerCandidates rows (layer rows j) b j next ↔
      ∃ k ≤ b, ∃ prev value, layer rows j k prev = some value ∧
        score = value + runCost rows k b j + nextCost rows k b j prev next := by
  simp only [layerCandidates,List.mem_flatMap,List.mem_range,List.mem_filterMap,mem_modes,true_and]
  constructor
  · rintro ⟨k,hk,prev,hscore⟩
    cases he : layer rows j k prev with
    | none => simp [he] at hscore
    | some v => exact ⟨k,Nat.le_of_lt_succ hk,prev,v,he,by simpa [he,eq_comm] using hscore⟩
  · rintro ⟨k,hk,prev,v,he,rfl⟩
    exact ⟨k,Nat.lt_succ_of_le hk,prev,by simp [he]⟩

private theorem boundary_width (i : ℕ) (mode : Mode) (h : ¬ (i = 0 ∧ mode = .diagonal)) :
    (if mode = .diagonal then i-1 else i) + (Mode.step mode).profileAdvance = i := by
  cases mode with
  | query => rfl
  | diagonal =>
    have h' : i ≠ 0 := fun he => h ⟨he,rfl⟩
    simp [Mode.step,Step.profileAdvance,Nat.sub_add_cancel (Nat.pos_of_ne_zero h')]

private theorem layer_spec {r : ℕ} (rows : Fin r → Row) (j : ℕ) :
    ∀ i mode,
      (∀ score, layer rows j i mode = some score → ∃ xs, QueryPrefix j i mode xs ∧ crossScore rows xs = score) ∧
      (∀ xs, QueryPrefix j i mode xs → ∃ score, layer rows j i mode = some score ∧ crossScore rows xs ≤ score) := by
  induction j with
  | zero =>
    intro i mode
    constructor
    · intro score hs
      by_cases h : i = 0 ∧ mode = .diagonal
      · obtain ⟨rfl,rfl⟩ := h
        have he : score = 0 := by simpa [layer,eq_comm] using hs
        exact ⟨[],.empty,by simp [crossScore,rowScoreFrom,he]⟩
      · simp [layer,h] at hs
    · intro xs hx
      cases hx with
      | empty => exact ⟨0,rfl,by simp [crossScore,rowScoreFrom]⟩
  | succ j ih =>
    intro i mode
    let b := if mode = .diagonal then i-1 else i
    constructor
    · intro score hs
      by_cases h : i = 0 ∧ mode = .diagonal
      · simp [layer,h] at hs
      · have hm : maxScore (layerCandidates rows (layer rows j) b j mode) = some score := by
          simpa [layer,h,b] using hs
        obtain ⟨k,hkb,prev,value,hval,he⟩ := (layerCandidate_mem rows j b mode score).mp (maxScore_mem hm)
        obtain ⟨xs,hxs,hx⟩ := (ih k prev).1 value hval
        have hsum : k + (b-k) = b := Nat.add_sub_of_le hkb
        have hb : b + (Mode.step mode).profileAdvance = i := boundary_width i mode h
        refine ⟨xs ++ List.replicate (b-k) .profile ++ [Mode.step mode],?_,?_⟩
        · simpa only [hsum,hb] using hxs.append (b-k) mode
        · rw [step_score rows hxs, hsum, hx, he]
    · intro xs hx
      have h := prefix_diag_positive hx
      cases hx with
      | @append _ k' prev ts ht d =>
        obtain ⟨best,hbest,hv⟩ := (ih k' prev).2 ts ht
        let width := k'+d+(Mode.step mode).profileAdvance
        have hb : (if mode = .diagonal then width-1 else width) = k'+d := by
          cases mode <;> simp [width,Mode.step,Step.profileAdvance]
        have hc := (layerCandidate_mem rows j (k'+d) mode
          (best + runCost rows k' (k'+d) j + nextCost rows k' (k'+d) j prev mode)).mpr
            ⟨k',by omega,prev,best,hbest,rfl⟩
        obtain ⟨out,hout,hbound⟩ := maxScore_bound hc
        refine ⟨out,?_,?_⟩
        · change layer rows (j+1) width mode = some out
          rw [layer, ite_eq_right h, hb]
          exact hout
        · rw [step_score rows ht]
          exact (by linarith : crossScore rows ts + runCost rows k' (k'+d) j +
            nextCost rows k' (k'+d) j prev mode ≤
              best + runCost rows k' (k'+d) j + nextCost rows k' (k'+d) j prev mode).trans hbound

private theorem finalCandidate_mem {r : ℕ} (rows : Fin r → Row) (width j : ℕ) (score : ℚ) :
    score ∈ finalCandidates rows width j ↔
      ∃ k ≤ width, ∃ mode value, layer rows j k mode = some value ∧
        score = value + runCost rows k width j := by
  simp only [finalCandidates,List.mem_flatMap,List.mem_range,List.mem_filterMap,mem_modes,true_and]
  constructor
  · rintro ⟨k,hk,mode,hscore⟩
    cases he : layer rows j k mode with
    | none => simp [he] at hscore
    | some v => exact ⟨k,Nat.le_of_lt_succ hk,mode,v,he,by simpa [he,eq_comm] using hscore⟩
  · rintro ⟨k,hk,mode,v,he,rfl⟩
    exact ⟨k,Nat.lt_succ_of_le hk,mode,by simp [he]⟩

private theorem optimum_bound {r : ℕ} (rows : Fin r → Row) (w j : ℕ) (path : List Step)
    (hp : legalPath w j path) : ∃ best, optimum rows w j = some best ∧ crossScore rows path ≤ best := by
  obtain ⟨j',k,d,prev,xs,hxs,rfl⟩ := path_has_tail path
  change Step.profileWidth (xs ++ List.replicate d .profile) = w ∧
    Step.queryWidth (xs ++ List.replicate d .profile) = j at hp
  rw [profileWidth_append,queryWidth_append,profileWidth_run,queryWidth_run,
    (prefix_width hxs).1,(prefix_width hxs).2,Nat.add_zero] at hp
  obtain ⟨rfl,rfl⟩ := hp
  obtain ⟨v,hv,hbound⟩ := (layer_spec rows j' k prev).2 xs hxs
  have he := (finalCandidate_mem rows (k+d) j' (v + runCost rows k (k+d) j')).mpr
    ⟨k,by omega,prev,v,hv,rfl⟩
  obtain ⟨best,hbest,hbest'⟩ := maxScore_bound he
  refine ⟨best,hbest,?_⟩
  rw [tail_score rows hxs]
  linarith

theorem singleton_update_optimal {r : ℕ} (rows : Fin r → Row) (width queryLength : ℕ) :
    ∃ path : List Step, legalPath width queryLength path ∧
      optimum rows width queryLength = some (crossScore rows path) ∧
      ∀ alt, legalPath width queryLength alt → crossScore rows alt ≤ crossScore rows path := by
  have hinit : legalPath width queryLength
      (List.replicate width .profile ++ List.replicate queryLength .query) := by
    change Step.profileWidth _ = _ ∧ Step.queryWidth _ = _
    simp [Step.profileWidth,Step.queryWidth,Step.profileAdvance,Step.queryAdvance]
  obtain ⟨best,hbest,_⟩ := optimum_bound rows width queryLength _ hinit
  have hm := maxScore_mem hbest
  obtain ⟨k,hk,mode,v,hv,he⟩ := (finalCandidate_mem rows width queryLength best).mp hm
  obtain ⟨xs,hxs,hscore⟩ := (layer_spec rows queryLength k mode).1 v hv
  let path := xs ++ List.replicate (width-k) .profile
  have hsum : k + (width-k) = width := Nat.add_sub_of_le hk
  have hp : legalPath width queryLength path := by
    change Step.profileWidth path = _ ∧ Step.queryWidth path = _
    simp [path,profileWidth_append,queryWidth_append,profileWidth_run,queryWidth_run,
      (prefix_width hxs).1,(prefix_width hxs).2,hsum]
  have hpath : crossScore rows path = best := by
    change crossScore rows (xs ++ List.replicate (width-k) .profile) = best
    rw [tail_score rows hxs,hsum,hscore,he]
  refine ⟨path,hp,by rw [hpath]; exact hbest,?_⟩
  intro alt ha
  obtain ⟨value,heq,hle⟩ := optimum_bound rows width queryLength alt ha
  rw [hpath]
  exact (Option.some.inj (heq.symm.trans hbest)) ▸ hle

end AnnotatedWSP
