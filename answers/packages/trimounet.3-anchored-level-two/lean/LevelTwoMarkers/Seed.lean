module

public import LevelTwoMarkers.MarkerDefs

@[expose] public section

namespace LevelTwoMarkers

variable {L K : Type} {test : L → L → K ⊕ L} {scan : L → L → Option K}
  {v : L} {valid : K → Prop}

lemma contest_bound (test : L → L → K ⊕ L) (a : L) (xs : List L) :
    (contests test a xs).2 ≤ xs.length := by
  induction xs generalizing a with
  | nil => simp [contests]
  | cons b xs ih =>
    rw [contests,List.length_cons]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

lemma contest_winner (a : L) (xs : List L)
    (ht : ∀ i j, Sum.elim valid (fun x => (i = v ∨ j = v) → x = v) (test i j))
    (hv : v ∈ a :: xs) :
    Sum.elim valid (· = v) (contests test a xs).1 := by
  induction xs generalizing a with
  | nil =>
    simp only [List.mem_singleton] at hv
    exact hv.symm
  | cons b xs ih =>
    have h := ht a b
    rw [contests]
    split
    next he => rwa [he] at h
    next c he =>
      rw [he] at h
      apply ih c
      rcases List.mem_cons.mp hv with e|hv
      · exact List.mem_cons.mpr (Or.inl (h (Or.inl e.symm)).symm)
      rcases List.mem_cons.mp hv with e|hv
      · exact List.mem_cons.mpr (Or.inl (h (Or.inr e.symm)).symm)
      exact List.mem_cons.mpr (Or.inr hv)

lemma seek_first (xs : List L) (hs : ∀ x k, scan v x = some k → valid k)
    (hx : ∃ x ∈ xs, scan v x ≠ none) :
    (∃ k, (seek scan v xs).1 = some k ∧ valid k) ∧ (seek scan v xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [seek,List.length_cons]
    split
    next k h => exact ⟨⟨k,rfl,hs _ _ h⟩,Nat.succ_le_succ (Nat.zero_le _)⟩
    next h =>
      obtain ⟨x,hx,he⟩ := hx
      have hx' : x ∈ xs := (List.mem_cons.mp hx).resolve_left (by rintro rfl; contradiction)
      obtain ⟨hv,hb⟩ := ih ⟨x,hx',he⟩
      exact ⟨hv,Nat.succ_le_succ hb⟩

/-- When non-seed duels preserve v and a scan from v has a witness, search is linear. -/
theorem seed_search {L K : Type} (a v : L) (xs : List L) (valid : K → Prop)
    (test : L → L → K ⊕ L) (scan : L → L → Option K) (hv : v ∈ a :: xs)
    (ht : ∀ i j, Sum.elim valid (fun x => (i = v ∨ j = v) → x = v) (test i j))
    (hs : ∀ x k, scan v x = some k → valid k)
    (hx : ∃ x ∈ a :: xs, scan v x ≠ none) :
    (∃ k, (discover test scan a xs).1 = some k ∧ valid k) ∧
    (discover test scan a xs).2 ≤ 2 * xs.length + 1 := by
  have hw := contest_winner a xs ht hv
  have hb := contest_bound test a xs
  unfold discover
  dsimp only
  split
  next k he =>
    rw [he] at hw
    exact ⟨⟨k,rfl,hw⟩,le_trans hb (by omega)⟩
  next c he =>
    rw [he] at hw
    change c = v at hw
    subst c
    obtain ⟨hw,hq⟩ := seek_first _ hs hx
    exact ⟨hw,Nat.add_le_add hb hq |>.trans (by simp only [List.length_cons]; omega)⟩

end LevelTwoMarkers
