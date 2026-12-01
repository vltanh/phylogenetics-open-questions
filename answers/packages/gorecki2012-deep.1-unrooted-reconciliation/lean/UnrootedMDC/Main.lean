module

public import UnrootedMDC.Reconciliation

@[expose] public section

namespace UnrootedMDC.Tree

variable {α : Type}

theorem frontier_extra_eq_hull (p : α → Bool) (a b : Tree α)
    (hp : hits p a || hits p b = true) :
    frontier p a b - 1 = edgeHull p a b + 2 -
      2 * (markedCount p a + markedCount p b) := by
  have h := frontier_count_edgeHull p a b hp
  omega

theorem sum_frontier_eq_hull (p : α → Bool) (qs : List (α → Bool))
    (hqs : SplitDominated p qs) (a b : Tree α)
    (hp : hits p a || hits p b = true)
    (hn : hits (compl p) a || hits (compl p) b = true) :
    (qs.map (fun q => frontier q a b - 1)).sum =
      (qs.map (fun q => edgeHull q a b + 2 -
        2 * (markedCount q a + markedCount q b))).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq : hits q a || hits q b = true := by
      rcases hqs q (by simp) with h | h
      · exact hits_mono h (.fork a b) hp
      · exact hits_mono h (.fork a b) hn
    have ht : SplitDominated p qs := fun r hr => hqs r (by simp [hr])
    simp only [List.map_cons, List.sum_cons]
    rw [frontier_extra_eq_hull q a b hq, ih ht]

theorem chooseMin_mem (f : Tree α → Nat) (fallback : Tree α) (ts : List (Tree α)) :
    chooseMin f fallback ts = fallback ∨ chooseMin f fallback ts ∈ ts := by
  induction ts with
  | nil => exact Or.inl rfl
  | cons t ts ih =>
    by_cases h : f t ≤ f (chooseMin f fallback ts)
    · simp [chooseMin, h]
    · simp only [chooseMin, if_neg h]
      rcases ih with ih | ih
      · exact Or.inl ih
      · exact Or.inr (List.mem_cons_of_mem t ih)

theorem chooseMin_le_fallback (f : Tree α → Nat) (fallback : Tree α)
    (ts : List (Tree α)) : f (chooseMin f fallback ts) ≤ f fallback := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    by_cases h : f t ≤ f (chooseMin f fallback ts)
    · simpa [chooseMin, h] using Nat.le_trans h ih
    · simpa [chooseMin, h] using ih

theorem chooseMin_le_mem (f : Tree α → Nat) (fallback : Tree α)
    (ts : List (Tree α)) (u : Tree α) (hu : u ∈ ts) :
    f (chooseMin f fallback ts) ≤ f u := by
  induction ts with
  | nil => simp at hu
  | cons t ts ih =>
    by_cases h : f t ≤ f (chooseMin f fallback ts)
    · simp only [chooseMin, if_pos h]
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Nat.le_refl _
      · exact Nat.le_trans h (ih hu)
    · simp only [chooseMin, if_neg h]
      rcases List.mem_cons.mp hu with rfl | hu
      · omega
      · exact ih hu

theorem wellFormed_disjoint (a b : Tree α) (h : WellFormed (.fork a b)) :
    ∀ x, x ∈ a.leaves → x ∉ b.leaves := by
  have hh := (List.nodup_append.mp h).2.2
  exact fun x ha hb => hh x ha x hb rfl

variable [DecidableEq α]

theorem split_hits_of_sameTaxa (a b s t : Tree α)
    (hdis : ∀ x, x ∈ s.leaves → x ∉ t.leaves)
    (hsame : SameTaxa (.fork a b) (.fork s t)) :
    let p : α → Bool := fun x => decide (x ∈ s.leaves)
    (hits p a || hits p b = true) ∧ (hits (compl p) a || hits (compl p) b = true) := by
  let p : α → Bool := fun x => decide (x ∈ s.leaves)
  constructor
  · change hits p (.fork a b) = true
    apply (hits_iff_mem_leaf p (.fork a b)).mpr
    obtain ⟨x, hx⟩ := exists_leaf s
    exact ⟨x, (hsame x).mpr (List.mem_append.mpr (Or.inl hx)), by simp [p, hx]⟩
  · change hits (compl p) (.fork a b) = true
    apply (hits_iff_mem_leaf (compl p) (.fork a b)).mpr
    obtain ⟨x, hx⟩ := exists_leaf t
    have hnx : x ∉ s.leaves := fun hxs => hdis x hxs hx
    exact ⟨x, (hsame x).mpr (List.mem_append.mpr (Or.inr hx)), by simp [compl, p, hnx]⟩

theorem edgeScore_eq_hullScore (a b s t : Tree α)
    (hdis : ∀ x, x ∈ s.leaves → x ∉ t.leaves)
    (hsame : SameTaxa (.fork a b) (.fork s t)) :
    edgeScore a b (.fork s t) = hullScore a b (.fork s t) := by
  obtain ⟨hp, hn⟩ := split_hits_of_sameTaxa a b s t hdis hsame
  exact sum_frontier_eq_hull (fun x => decide (x ∈ s.leaves))
    (speciesColors (.fork s t)) (speciesColors_splitDominated s t hdis) a b hp hn

theorem literal_reconciliation_hull_minimum (a b s t : Tree α)
    (hdis : ∀ x, x ∈ s.leaves → x ∉ t.leaves)
    (hsame : SameTaxa (.fork a b) (.fork s t)) :
    ∃ g ∈ rootings a b,
      extraScore g (.fork s t) = hullScore a b (.fork s t) ∧
      ∀ g' ∈ rootings a b, extraScore g (.fork s t) ≤ extraScore g' (.fork s t) := by
  obtain ⟨g, hg, heq, hmin⟩ := literal_reconciliation_minimum a b s t hdis hsame
  exact ⟨g, hg, heq.trans (edgeScore_eq_hullScore a b s t hdis hsame), hmin⟩

theorem bestSpeciesRoot_mem (a b s t : Tree α) : bestSpeciesRoot a b s t ∈ rootings s t := by
  rcases chooseMin_mem (hullScore a b) (.fork s t) (rootings s t) with h | h
  · rw [bestSpeciesRoot, h]
    exact rootings_initial s t
  · exact h

/-- The joint optimum is obtained by minimizing only the species-root hull
scores. The witness gene rooting is proved to exist from its literal tree. -/
theorem joint_optimum_by_hull_scores (a b s t : Tree α)
    (hwell : WellFormed (.fork s t)) (hsame : SameTaxa (.fork a b) (.fork s t)) :
    ∃ g ∈ rootings a b,
      extraScore g (bestSpeciesRoot a b s t) = hullScore a b (bestSpeciesRoot a b s t) ∧
      ∀ s' ∈ rootings s t, ∀ g' ∈ rootings a b,
        extraScore g (bestSpeciesRoot a b s t) ≤ extraScore g' s' := by
  have hbest := bestSpeciesRoot_mem a b s t
  obtain ⟨u, v, huv⟩ := rootings_is_fork s t (bestSpeciesRoot a b s t) hbest
  have hp := rootings_leaves_perm s t (bestSpeciesRoot a b s t) hbest
  have hw : WellFormed (.fork u v) := by
    rw [← huv]
    exact hp.nodup_iff.mpr hwell
  have he : SameTaxa (.fork a b) (.fork u v) := by
    intro x
    rw [← huv]
    exact (hsame x).trans hp.mem_iff.symm
  obtain ⟨g, hg, hcost, _⟩ := literal_reconciliation_hull_minimum a b u v
    (wellFormed_disjoint u v hw) he
  rw [← huv] at hcost
  refine ⟨g, hg, hcost, ?_⟩
  intro s' hs' g' hg'
  obtain ⟨u', v', rfl⟩ := rootings_is_fork s t s' hs'
  have hp' := rootings_leaves_perm s t (.fork u' v') hs'
  have hw' : WellFormed (.fork u' v') := hp'.nodup_iff.mpr hwell
  have he' : SameTaxa (.fork a b) (.fork u' v') := fun x =>
    (hsame x).trans hp'.mem_iff.symm
  have hscores := edgeScore_eq_hullScore a b u' v' (wellFormed_disjoint u' v' hw') he'
  have hchoice := chooseMin_le_mem (hullScore a b) (.fork s t) (rootings s t)
    (.fork u' v') hs'
  rw [hcost]
  apply Nat.le_trans hchoice
  rw [← hscores]
  exact sum_frontier_le_cover (speciesColors (.fork u' v')) a b g' hg'

theorem clades_eq_self_cons_proper (s : Tree α) : clades s = s :: properClades s := by
  cases s <;> rfl

theorem edgeScore_fork (a b s t : Tree α) :
    edgeScore a b (.fork s t) = (frontier (cladeColor s) a b - 1) + edgeScore a b s +
      (frontier (cladeColor t) a b - 1) + edgeScore a b t := by
  have one (u : Tree α) :
      ((u.clades.map cladeColor).map (fun q => frontier q a b - 1)).sum =
        (frontier (cladeColor u) a b - 1) + edgeScore a b u := by
    rw [clades_eq_self_cons_proper]
    rfl
  change (((clades s ++ clades t).map cladeColor).map
    (fun q => frontier q a b - 1)).sum = _
  rw [List.map_append, List.map_append, List.sum_append, one s, one t]
  omega

/-- Exact local update when the species root moves across a degree-three
vertex. Only the two clusters incident to that vertex change. -/
theorem edgeScore_root_rotation (a b s t u : Tree α) :
    edgeScore a b (.fork (.fork s t) u) + (frontier (cladeColor (.fork t u)) a b - 1) =
      edgeScore a b (.fork s (.fork t u)) + (frontier (cladeColor (.fork s t)) a b - 1) := by
  simp only [edgeScore_fork]
  omega

end UnrootedMDC.Tree
