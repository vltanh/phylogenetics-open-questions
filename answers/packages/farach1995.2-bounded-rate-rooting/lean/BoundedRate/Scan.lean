import BoundedRate.Edge

namespace BoundedRate

theorem positive_regular (t : Tree) (ht : Positive t) : Regular t := by
  induction t with
  | leaf i => trivial
  | stem l t ih => exact ⟨le_of_lt ht.1, ih ht.2⟩
  | fork a b ia ib => exact ⟨ia ht.1, ib ht.2.1, ht.2.2.1, ht.2.2.2⟩

theorem cache_correct (t : Tree) : cacheValue (cache t) = summary t := by
  induction t with
  | leaf i => rfl
  | stem l t ih =>
      change extend l (cacheValue (cache t)) = extend l (summary t)
      rw [ih]
  | fork a b ia ib =>
      change merge (cacheValue (cache a)) (cacheValue (cache b)) = merge (summary a) (summary b)
      rw [ia, ib]

theorem scan_correct (t outside : Tree) :
    scan (summary outside) (cache t) = (cutsFrom outside t).map summarizeEdge := by
  induction t generalizing outside with
  | leaf i => rfl
  | stem l t ih =>
    simp only [cache, scan, cutsFrom, List.map_cons, summarizeEdge, cache_correct]
    congr 1
    exact ih (.stem l outside)
  | fork a b ia ib =>
    simp only [cache, scan, cutsFrom, List.map_append, cache_correct]
    rw [show merge (summary outside) (summary b) = summary (.fork outside b) by rfl,
      show merge (summary outside) (summary a) = summary (.fork outside a) by rfl,
      ia, ib]

theorem scan_all_correct (e : EdgeView) :
    scanAll e = (allCuts e).map summarizeEdge := by
  simp only [scanAll, allCuts, List.map_cons, List.map_append, summarizeEdge, cache_correct]
  change _ :: (scan (summary (.stem e.length e.right)) (cache e.left) ++
    scan (summary (.stem e.length e.left)) (cache e.right)) = _
  rw [scan_correct, scan_correct, List.cons_append]

theorem scan_acc_correct (t : Cached) (outside : Summary) (acc : List EdgeSummary) :
    scanAcc outside t acc = scan outside t ++ acc := by
  induction t generalizing outside acc with
  | leaf i => rfl
  | stem l t v ih => simp [scanAcc, scan, ih]
  | fork a b v ia ib => simp [scanAcc, scan, ia, ib, List.append_assoc]

/-- Theorem 6: the linear traversal gives exactly the mathematical edge summaries. -/
theorem fast_scan_all_correct (e : EdgeView) :
    fastScanAll e = (allCuts e).map summarizeEdge := by
  have heq : fastScanAll e = scanAll e := by
    simp [fastScanAll, scanAll, scan_acc_correct]
  rw [heq, scan_all_correct]

theorem cuts_count (t outside : Tree) : (cutsFrom outside t).length = stems t := by
  induction t generalizing outside with
  | leaf i => rfl
  | stem l t ih => simp [cutsFrom, stems, ih, Nat.add_comm]
  | fork a b ia ib => simp [cutsFrom, stems, ia, ib]

theorem all_cuts_count (e : EdgeView) :
    (fastScanAll e).length = 1 + stems e.left + stems e.right := by
  rw [fast_scan_all_correct, List.length_map]
  simp [allCuts, cuts_count, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem cuts_valid (t outside : Tree) (ht : Positive t) (ho : Positive outside)
    (hnear : 0 < minDepth outside) :
    ∀ e ∈ cutsFrom outside t, ValidEdge e := by
  induction t generalizing outside with
  | leaf i => simp [cutsFrom]
  | stem l t ih =>
    intro e he
    rcases List.mem_cons.mp he with he | he
    · subst e
      exact ⟨ht.1, ht.2, ho⟩
    · exact ih (.stem l outside) ht.2 ⟨ht.1, ho⟩
        (by dsimp [minDepth]; linarith [ht.1]) e he
  | fork a b ia ib =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ia (.fork outside b) ht.1
        ⟨ho, ht.2.1, hnear, ht.2.2.2⟩
        (lt_min hnear ht.2.2.2) e he
    · exact ib (.fork outside a) ht.2.1
        ⟨ho, ht.1, hnear, ht.2.2.1⟩
        (lt_min hnear ht.2.2.1) e he

theorem all_cuts_valid (e : EdgeView) (he : ValidEdge e) :
    ∀ f ∈ allCuts e, ValidEdge f := by
  intro f hf
  rcases List.mem_cons.mp hf with hf | hf
  · simpa [hf] using he
  · have hma := (depth_bounds e.left
      (regular_nonnegative _ (positive_regular _ he.2.1))).1
    have hmb := (depth_bounds e.right
      (regular_nonnegative _ (positive_regular _ he.2.2))).1
    rcases List.mem_append.mp hf with hf | hf
    · exact cuts_valid e.left (.stem e.length e.right) he.2.1 ⟨he.1, he.2.2⟩
        (by dsimp [minDepth]; linarith [he.1]) f hf
    · exact cuts_valid e.right (.stem e.length e.left) he.2.2 ⟨he.1, he.2.1⟩
        (by dsimp [minDepth]; linarith [he.1]) f hf

theorem fold_min_le_iff {α : Type*} (score : α → ℝ) (xs : List α) (z R : ℝ) :
    xs.foldl (fun a b => min a (score b)) z ≤ R ↔
      z ≤ R ∨ ∃ x ∈ xs, score x ≤ R := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, min_le_iff, List.mem_cons]
    constructor
    · rintro ((hz | hx) | ⟨y, hy, hys⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨x, Or.inl rfl, hx⟩
      · exact Or.inr ⟨y, Or.inr hy, hys⟩
    · rintro (hz | ⟨y, hy, hys⟩)
      · exact Or.inl (Or.inl hz)
      · rcases hy with rfl | hy
        · exact Or.inl (Or.inr hys)
        · exact Or.inr ⟨y, hy, hys⟩

theorem fold_min_lower {α : Type*} (score : α → ℝ) (xs : List α) (z c : ℝ)
    (hz : c ≤ z) (hx : ∀ x ∈ xs, c ≤ score x) :
    c ≤ xs.foldl (fun a b => min a (score b)) z := by
  induction xs generalizing z with
  | nil => exact hz
  | cons x xs ih =>
    exact ih (min z (score x)) (le_min hz (hx x (List.mem_cons_self)))
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))

theorem global_need_one (e : EdgeView) : 1 ≤ globalNeed e := by
  exact fold_min_lower scoreView (allCuts e) (scoreView e) 1
    (edge_need_one _ _ _) (fun f _ => edge_need_one _ _ _)

/-- Theorem 7: exact optimum over every edge of the unrooted input. -/
theorem global_optimum_iff (R : ℝ) (hR : 1 ≤ R) (e : EdgeView) (he : ValidEdge e) :
    AnyRoot R e ↔ globalNeed e ≤ R := by
  unfold globalNeed
  rw [fold_min_le_iff]
  constructor
  · rintro ⟨f, hf, hx⟩
    have hv := all_cuts_valid e he f hf
    exact Or.inr ⟨f, hf, (edge_optimum_iff R f.length hR hv.1 f.left f.right
      (positive_regular _ hv.2.1) (positive_regular _ hv.2.2)).mp hx⟩
  · intro hh
    obtain ⟨f, hf, hs⟩ : ∃ f ∈ allCuts e, scoreView f ≤ R := by
      rcases hh with hh | hh
      · exact ⟨e, List.mem_cons_self, hh⟩
      · exact hh
    have hv := all_cuts_valid e he f hf
    exact ⟨f, hf, (edge_optimum_iff R f.length hR hv.1 f.left f.right
      (positive_regular _ hv.2.1) (positive_regular _ hv.2.2)).mpr hs⟩

theorem global_attains (e : EdgeView) (he : ValidEdge e) : AnyRoot (globalNeed e) e := by
  exact (global_optimum_iff _ (global_need_one e) e he).mpr le_rfl

/-- Computing with cached summaries gives the same exact optimum. -/
theorem global_computation (e : EdgeView) :
    (fastScanAll e).foldl (fun r f => min r (scoreSummary f)) (scoreView e) = globalNeed e := by
  rw [fast_scan_all_correct]
  have h : ∀ (xs : List EdgeView) (z : ℝ),
      (xs.map summarizeEdge).foldl (fun r f => min r (scoreSummary f)) z =
        xs.foldl (fun r f => min r (scoreView f)) z := by
    intro xs
    induction xs with
    | nil => intro z; rfl
    | cons x xs ih =>
      intro z
      exact ih (min z (scoreView x))
  exact h _ _

end BoundedRate
