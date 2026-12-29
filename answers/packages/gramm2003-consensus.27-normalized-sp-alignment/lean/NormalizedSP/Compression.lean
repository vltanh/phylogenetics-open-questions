import NormalizedSP.Columns

namespace NormalizedSP

def decodeRow {A : Type*} {n : ℕ} (r : Fin n → Option A) : List A :=
  (List.ofFn r).filterMap id

def Chosen {R : Type*} (groups : List (List R)) (ys : List (ℕ × R)) : Prop :=
  List.Forall₂ (fun g z => z.1 = g.length ∧ z.2 ∈ g) groups ys

theorem synchronized_has_weights {R : Type*} {groups : List (List R)} {out : List R}
    (h : Synchronized groups out) :
    ∃ ys : List (ℕ × R), Chosen groups ys ∧ expand ys = out := by
  induction h with
  | nil => exact ⟨[], List.Forall₂.nil, rfl⟩
  | @cons g gs x out hx htail ih =>
      obtain ⟨ys, hc, he⟩ := ih
      exact ⟨(g.length, x) :: ys, List.Forall₂.cons ⟨rfl, hx⟩ hc,
        by simp [expand, he]⟩

theorem chosen_weights {R : Type*} {groups : List (List R)} {ys : List (ℕ × R)}
    (h : Chosen groups ys) : ys.map Prod.fst = groups.map List.length := by
  induction h with
  | nil => rfl
  | cons h htail ih => simp [h.1, ih]

theorem chosen_mem {R : Type*} {groups : List (List R)} {ys : List (ℕ × R)}
    (h : Chosen groups ys) {z : ℕ × R} (hz : z ∈ ys) :
    ∃ g ∈ groups, z.1 = g.length ∧ z.2 ∈ g := by
  induction h with
  | nil => simp at hz
  | @cons g z' gs zs h htail ih =>
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨g, by simp, h⟩
      · obtain ⟨a, ha, hc⟩ := ih hz
        exact ⟨a, by simp [ha], hc⟩

theorem chosen_positive {R : Type*} {groups : List (List R)} {ys : List (ℕ × R)}
    (h : Chosen groups ys) (hne : ∀ g ∈ groups, g ≠ []) :
    ∀ z ∈ ys, 1 ≤ z.1 := by
  intro z hz
  obtain ⟨g, hg, he, _⟩ := chosen_mem h hz
  have hp : 0 < g.length := List.length_pos_iff.mpr (hne g hg)
  omega

theorem chosen_length {R : Type*} {groups : List (List R)} {ys : List (ℕ × R)}
    (h : Chosen groups ys) : ys.length = groups.length := by
  have hh := congrArg List.length (chosen_weights h)
  simpa using hh

theorem chosen_distinct {A : Type*} [DecidableEq A] {n : ℕ}
    {groups : List (List (Fin n → Option A))} {ys : List (ℕ × (Fin n → Option A))}
    (h : Chosen groups ys)
    (hd : groups.Pairwise (fun g h => ∀ x ∈ g, ∀ y ∈ h, decodeRow x ≠ decodeRow y)) :
    ys.Pairwise (fun a b => 1 ≤ hamming a.2 b.2) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons g z gs zs hz htail ih =>
      obtain ⟨hg, hgs⟩ := List.pairwise_cons.mp hd
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih hgs⟩
      intro y hy
      obtain ⟨a, ha, _, hya⟩ := chosen_mem htail hy
      exact distinct_decoding_hamming decodeRow z.2 y.2 (hg a ha z.2 hz.2 y.2 hya)

/-- Actual padded rows, actual erasure of gaps, and actual positive multiplicities. -/
theorem compress_alignment {A : Type*} [DecidableEq A] {n : ℕ}
    (groups : List (List (Fin n → Option A)))
    (hne : ∀ g ∈ groups, g ≠ [])
    (hsame : ∀ g ∈ groups, ∀ x ∈ g, ∀ y ∈ g, decodeRow x = decodeRow y) :
    ∃ ys : List (ℕ × (Fin n → Option A)),
      Chosen groups ys ∧
      (expand ys).map decodeRow = groups.flatten.map decodeRow ∧
      weightedCost hamming ys ≤ pairCost hamming groups.flatten := by
  obtain ⟨out, hout, hcost⟩ := synchronize_all hamming hamming_symmetric hamming_zero
    groups hne []
  obtain ⟨ys, hchosen, he⟩ := synchronized_has_weights hout
  refine ⟨ys, hchosen, ?_, ?_⟩
  · rw [he]
    exact synchronized_preserves_input decodeRow hout hsame
  · rw [← weighted_expansion hamming hamming_zero, he]
    simpa using hcost

/-- Compression plus the sharp interclass inequality yields the input-size reduction. -/
theorem compressed_alignment_class_bound {A : Type*} [DecidableEq A] {n : ℕ}
    (groups : List (List (Fin n → Option A))) (K : ℕ)
    (hne : ∀ g ∈ groups, g ≠ [])
    (hsame : ∀ g ∈ groups, ∀ x ∈ g, ∀ y ∈ g, decodeRow x = decodeRow y)
    (hdiff : groups.Pairwise (fun g h => ∀ x ∈ g, ∀ y ∈ h, decodeRow x ≠ decodeRow y))
    (hq : 2 ≤ groups.length) (hcost : pairCost hamming groups.flatten ≤ K) :
    groups.length ≤ 2 * (K / ((groups.map List.length).sum - 1)) + 1 := by
  obtain ⟨ys, hc, _, hsc⟩ := compress_alignment groups hne hsame
  have hh := synchronized_class_bound hamming ys K (chosen_positive hc hne)
    (by simpa [chosen_length hc] using hq) (chosen_distinct hc hdiff) (hsc.trans hcost)
  simpa [chosen_length hc, chosen_weights hc] using hh

theorem pairCost_perm {R : Type*} (d : R → R → ℕ)
    (hs : ∀ x y, d x y = d y x) {xs ys : List R} (h : xs.Perm ys) :
    pairCost d xs = pairCost d ys := by
  induction h with
  | nil => rfl
  | @cons x xs ys hp ih =>
      have hsum := (hp.map (d x)).sum_eq
      simp only [pairCost, hsum, ih]
  | swap x y xs =>
      simp only [pairCost, List.map_cons, List.sum_cons]
      rw [hs x y]
      omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

end NormalizedSP
