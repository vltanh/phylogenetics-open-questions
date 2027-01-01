module

public import EditRadius.Align

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem pairing (s t : Word) : Path (max s.length t.length) s t := by
  induction s generalizing t with
  | nil =>
    induction t with
    | nil => exact .nil
    | cons b t ih => simpa using ih.add b
  | cons a s ih =>
    cases t with
    | nil => simpa using (ih []).drop a
    | cons b t =>
      exact ((ih t).pair (a:=a) (b:=b) (i:=1) (Or.inr le_rfl)).more (by simp)

private theorem best (s t : Word) : Path (lev s t) s t :=
  Nat.sInf_mem (s:={n | Path n s t}) ⟨_,pairing s t⟩

private theorem reversePath {s t : Word} {n : ℕ} (h : Path n s t) : Path n t s := by
  induction h with
  | nil => exact .nil
  | drop a _ ih => exact ih.add a
  | add b _ ih => exact ih.drop b
  | pair ok _ ih => exact ih.pair (ok.imp_left Eq.symm)

private theorem tightPath {s t : Word} {n : ℕ} (p : Path n s t)
    (eq : s.length + n = t.length) : s.Sublist t := by
  induction p with
  | nil => exact .slnil
  | drop a h _ => have := h.band; simp only [List.length_cons] at eq; omega
  | add b _ ih => exact .cons b (ih (by simp only [List.length_cons] at eq; omega))
  | @pair k i u v a b ok h ih =>
    have := h.band
    simp only [List.length_cons] at eq
    rw [ok.resolve_right (by omega)]
    exact .cons_cons b (ih (by omega))

private theorem subPath {s t : Word} (h : s.Sublist t) :
    Path (t.length - s.length) s t := by
  induction h with
  | slnil => exact .nil
  | cons a h ih =>
    have := h.length_le
    exact (ih.add a).more (by simp only [List.length_cons]; omega)
  | cons_cons a _ ih =>
    exact (ih.pair (a:=a) (b:=a) (i:=0) (Or.inl rfl)).more (by simp)

/-- **Lemma 1** (`lem:distance`). A unit alignment of cost at most the budget exists exactly when the distance meets the budget. -/
theorem lev_iff (s t : Word) (n : ℕ) : lev s t ≤ n ↔ Path n s t := by
  exact ⟨(best s t).more, fun h => Nat.sInf_le (s:={n | Path n s t}) h⟩

/-- **Lemma 1** (`lem:distance`). Symmetry of alignment distance. -/
theorem lev_symm (s t : Word) : lev s t = lev t s := by
  exact le_antisymm ((lev_iff ..).mpr (reversePath (best t s)))
    ((lev_iff ..).mpr (reversePath (best s t)))

/-- **Lemma 1** (`lem:distance`). Triangle inequality by composing alignment paths. -/
theorem lev_triangle (s t u : Word) : lev s u ≤ lev s t + lev t u := by
  exact (lev_iff ..).mpr (chainPath (best s t) (best t u))

/-- **Lemma 1** (`lem:distance`). Length difference bounded by distance. -/
theorem lev_band (s t : Word) :
    s.length ≤ t.length + lev s t ∧ t.length ≤ s.length + lev s t := by
  exact (best s t).band

/-- **Lemma 1** (`lem:distance`). Upper bound by the larger length. -/
theorem lev_max (s t : Word) : lev s t ≤ max s.length t.length := by
  exact (lev_iff ..).mpr (pairing s t)

/-- **Lemma 1** (`lem:distance`). Subadditivity under concatenation. -/
theorem lev_append (s t u v : Word) :
    lev (s ++ u) (t ++ v) ≤ lev s t + lev u v := by
  exact (lev_iff ..).mpr ((best s t).append (best u v))

/-- **Lemma 1** (`lem:distance`). Equality in the oriented length bound is equivalent to subsequence containment. -/
theorem length_tight (s t : Word) :
    s.length + lev s t = t.length ↔ s.Sublist t := by
  refine ⟨tightPath (best s t),fun h => ?_⟩
  have := (lev_iff ..).mpr (subPath h)
  have := lev_band s t
  have := h.length_le
  omega

/-- **Lemma 1** (`lem:distance`). Letter maps do not increase distance. -/
theorem lev_map (f : ℕ → ℕ) (s t : Word) : lev (s.map f) (t.map f) ≤ lev s t := by
  apply (lev_iff ..).mpr
  generalize hk : lev s t = n
  have h : Path n s t := hk ▸ best s t
  clear hk
  induction h with
  | nil => exact .nil
  | drop a _ ih => exact ih.drop _
  | add b _ ih => exact ih.add _
  | pair p _ ih => exact ih.pair (p.imp_left (congrArg f))

end EditRadius
