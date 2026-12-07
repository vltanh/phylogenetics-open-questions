module
public import AlignmentDetours.Order

public section

namespace AlignmentDetours

private def joins {V : Type} (edge : V → V → Prop) (a b : List V) : Prop :=
  ∀ x y, a.getLast? = some x → b.head? = some y → edge x y

private theorem walk_append {V : Type} (edge : V → V → Prop) (a b : List V) :
    Walk edge (a ++ b) ↔ Walk edge a ∧ Walk edge b ∧ joins edge a b := by
  induction a with
  | nil => simp [Walk, joins]
  | cons x xs ih =>
      cases xs with
      | nil =>
          cases b with
          | nil => simp [Walk, joins]
          | cons y ys => simp [Walk, joins, and_comm]
      | cons y ys =>
          have h : Walk edge (x :: y :: ys ++ b) ↔ edge x y ∧ Walk edge ((y::ys) ++ b) := by
            simp [Walk]
          change Walk edge (x :: y :: ys ++ b) ↔ _
          rw [h, ih]
          simp [Walk, joins, and_assoc]

private def joinCount {V J : Type} (label : V → V → Summary J) (a b : List V) : Summary J :=
  match a.getLast?, b.head? with
  | some x, some y => label x y
  | _, _ => 0

private theorem pathCount_append {V J : Type} (label : V → V → Summary J) (a b : List V) :
    pathCount label (a ++ b) = pathCount label a + pathCount label b + joinCount label a b := by
  induction a with
  | nil => simp [pathCount, joinCount]
  | cons x xs ih =>
      cases xs with
      | nil =>
          cases b with
          | nil => simp [pathCount, joinCount]
          | cons y ys => simp [pathCount, joinCount, add_comm]
      | cons y ys =>
          change label x y + pathCount label ((y::ys) ++ b) = _
          rw [ih]
          simp [pathCount, joinCount, add_assoc]

theorem splice_difference {V J : Type} (edge : V → V → Prop) (label : V → V → Summary J)
    (s t a b : V) (before p q after : List V)
    (hp : AlignmentPath edge a b p) (hq : AlignmentPath edge a b q)
    (h : AlignmentPath edge s t (before ++ p ++ after)) :
    AlignmentPath edge s t (before ++ q ++ after) ∧
      pathCount label (before ++ q ++ after) - pathCount label (before ++ p ++ after) =
        pathCount label q - pathCount label p := by
  obtain ⟨hph, hpt, hpw⟩ := hp
  obtain ⟨hqh, hqt, hqw⟩ := hq
  obtain ⟨hs, ht, hw⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [List.head?_append, hph, hqh] using hs
  · simpa [List.getLast?_append, hpt, hqt] using ht
  · rw [walk_append, walk_append] at hw ⊢
    refine ⟨⟨hw.1.1, hqw, ?_⟩, hw.2.1, ?_⟩
    · simpa [joins, hph, hqh] using hw.1.2.2
    · simpa [joins, List.getLast?_append, hpt, hqt] using hw.2.2
  · have j1 : joinCount label before q = joinCount label before p := by
      simp [joinCount, hph, hqh]
    have j2 : joinCount label (before ++ q) after = joinCount label (before ++ p) after := by
      simp [joinCount, List.getLast?_append, hpt, hqt]
    simp only [pathCount_append, j1, j2]
    abel

private theorem weighted_zero {J B : Type} [Fintype J] (s : Finset B)
    (row : B → Summary J) (c : B → ℕ) (w : J → ℝ)
    (hzero : ∀ j, ∑ b ∈ s, (c b : ℤ) * row b j = 0) :
    ∑ b ∈ s, (c b : ℝ) * cost w (row b) = 0 := by
  have hs (j : J) : (∑ b ∈ s, (c b : ℝ) * (row b j : ℝ)) = 0 := by
    exact_mod_cast hzero j
  unfold cost
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have eq : ∑ b ∈ s, (c b : ℝ) * (w j * (row b j : ℝ)) =
      w j * ∑ b ∈ s, (c b : ℝ) * (row b j : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp [eq, hs j]

theorem balanced_obstructs_positive_cost {J : Type} [Fintype J] (D : Set (Summary J)) (L : ℕ)
    (h : Balanced D L) (w : J → ℝ) :
    ¬ ∀ d ∈ D, 0 < cost w d := by
  intro all
  obtain ⟨B, hb, hsub, _, c, hc, hz⟩ := h
  have ht : 0 < ∑ b ∈ B, (c b : ℝ) * cost w b := by
    exact Finset.sum_pos (fun b hB => mul_pos (by exact_mod_cast (hc b hB).1) (all b (hsub hB))) hb
  have h0 := weighted_zero B (fun d => d) c w hz
  rw [h0] at ht
  exact lt_irrefl 0 ht

theorem marked_balance_obstructs_cost {J : Type} [Fintype J]
    (D : Set (Summary J × Bool)) (L : ℕ) (h : MarkedBalanced D L) (w : J → ℝ) :
    ¬ ∀ r ∈ D, 0 ≤ cost w r.1 ∧ (r.2 = true → 0 < cost w r.1) := by
  intro all
  obtain ⟨B, ⟨r, hr, hm⟩, hsub, _, c, hc, hz⟩ := h
  have ht : 0 < ∑ b ∈ B, (c b : ℝ) * cost w b.1 := by
    refine Finset.sum_pos' (fun b hB => mul_nonneg (by positivity) (all b (hsub hB)).1) ?_
    exact ⟨r,hr,mul_pos (by exact_mod_cast (hc r hr).1) ((all r (hsub hr)).2 hm)⟩
  rw [weighted_zero B Prod.fst c w hz] at ht
  exact lt_irrefl 0 ht

theorem realizable_detour_costs {O J V : Type} [Fintype J]
    (edge : O → V → V → Prop) (label : O → V → V → Summary J) (s t : V)
    (chosen : O → List V) (hc : ∀ z, AlignmentPath (edge z) s t (chosen z))
    (hr : Realizable edge label s t chosen) :
    ∃ w : J → ℝ, ∀ d ∈ detourRows edge label chosen, 0 < cost w d := by
  obtain ⟨w, hw⟩ := hr
  refine ⟨w, fun d hd => ?_⟩
  obtain ⟨z, hn, before, after, p, q, a, b, heq, hp, hq, _, _, hd⟩ := hd
  have cp := hc z
  rw [heq] at cp
  obtain ⟨valid, count⟩ := splice_difference (edge z) (label z) s t a b before p q after hp hq cp
  rw [← heq, ← hd] at count
  have hne : pathCount (label z) (before ++ q ++ after) ≠ pathCount (label z) (chosen z) := by
    intro h
    rw [h, sub_self] at count
    exact hn count.symm
  rw [← count]
  exact hw z (before ++ q ++ after) valid hne

theorem realizable_excludes_balanced_detours {O J V : Type} [Fintype J]
    (edge : O → V → V → Prop) (label : O → V → V → Summary J) (s t : V)
    (chosen : O → List V) (hc : ∀ z, AlignmentPath (edge z) s t (chosen z))
    (L : ℕ) (hr : Realizable edge label s t chosen) :
    ¬ Balanced (detourRows edge label chosen) L := by
  intro hb
  obtain ⟨w,hw⟩ := realizable_detour_costs edge label s t chosen hc hr
  exact balanced_obstructs_positive_cost _ _ hb w hw

end AlignmentDetours
