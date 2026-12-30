module

public import SparseBirooted.Kernel

@[expose] public section

namespace SparseBirooted

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
private theorem sum_add (L : List α) (f g : α → Nat) :
    (L.map (fun v => f v + g v)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons v vs ih => simp [ih, Nat.add_assoc, Nat.add_left_comm]

private theorem sum_one (L : List α) (h : L.Nodup) (v : α) :
    (L.map (fun w => if w = v then 1 else 0)).sum = if v ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨hw,hs⟩ := List.nodup_cons.mp h
    by_cases he : w = v
    · subst w
      simp [hw, ih hs]
    · simp [he, Ne.symm he, ih hs]

private theorem quartet_weight (L : List α) (h : L.Nodup) (q : Quartet α)
    (hv : q.Valid) (hl : ∀ v, q.Uses v → v ∈ L) :
    (L.map (fun v => if q.Uses v then 1 else 0)).sum = 4 := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := hv
  have e : (fun v => if q.Uses v then 1 else 0) =
      (fun v => (if v = q.a then 1 else 0) + (if v = q.b then 1 else 0) +
        (if v = q.c then 1 else 0) + (if v = q.d then 1 else 0)) := by
    funext v
    by_cases ha : v = q.a
    · subst v; simp [Quartet.Uses, ab, ac, ad]
    by_cases hb : v = q.b
    · subst v; simp [Quartet.Uses, ha, bc, bd]
    by_cases hc : v = q.c
    · subst v; simp [Quartet.Uses, ha, hb, cd]
    simp [Quartet.Uses,ha,hb,hc]
  rw [e, sum_add, sum_add, sum_add]
  have a := hl _ (.inl rfl)
  have b := hl _ (.inr (.inl rfl))
  have c := hl _ (.inr (.inr (.inl rfl)))
  have d := hl _ (.inr (.inr (.inr rfl)))
  simp [sum_one L h, a, b, c, d]

/-- `lem:incidence` The sum of label frequencies equals four times the record count. -/
theorem total_incidence (L : List α) (Q : List (Quartet α)) (h : L.Nodup)
    (hv : ∀ q ∈ Q, q.Valid) (hl : ∀ q ∈ Q, ∀ v, q.Uses v → v ∈ L) :
    (L.map (fun v => occurrences v Q)).sum = 4 * Q.length := by
  induction Q with
  | nil => simp [occurrences]
  | cons q qs ih =>
    have ht := ih (fun t ht => hv _ (List.mem_cons_of_mem _ ht))
      (fun t ht => hl _ (List.mem_cons_of_mem _ ht))
    have hh := quartet_weight L h q (hv _ List.mem_cons_self) (hl _ List.mem_cons_self)
    simp only [occurrences, List.countP_cons, decide_eq_true_eq, List.length_cons] at ht ⊢
    rw [sum_add, ht, hh, Nat.mul_succ]

/-- `lem:incidence` Root frequencies sum to the record count plus the overlap. -/
theorem cover_incidence (Q : List (Quartet α)) (x y : α)
    (h : ∀ q ∈ Q, q.Uses x ∨ q.Uses y) :
    occurrences x Q + occurrences y Q = Q.length + overlap Q x y := by
  induction Q with
  | nil => rfl
  | cons q qs ih =>
    have ht := ih (fun t ht => h _ (List.mem_cons_of_mem _ ht))
    have hh := h q List.mem_cons_self
    simp only [occurrences, overlap, List.countP_cons, decide_eq_true_eq, List.length_cons] at ht ⊢
    rcases hh with hx|hy
    · by_cases hy : q.Uses y <;> simp [hx,hy] at ht ⊢ <;> omega
    · by_cases hx : q.Uses x <;> simp [hx,hy] at ht ⊢ <;> omega

private theorem sum_scale (L : List α) (h : L.Nodup) (v : α) (hv : v ∈ L) (w : Nat) :
    (L.map (fun u => if u = v then w else 0)).sum = w := by
  have e (R : List α) : (R.map (fun u => if u = v then w else 0)).sum =
      (R.map (fun u => if u = v then 1 else 0)).sum * w := by
    induction R with
    | nil => simp
    | cons a as ih =>
      by_cases ha : a = v <;> simp [ha, ih, Nat.add_mul]
  rw [e, sum_one L h]
  simp [hv]

private theorem split_sum (L : List α) (h : L.Nodup) (x y : α)
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) (f : α → Nat) :
    (L.map f).sum =
      (L.map (fun v => if v = x ∨ v = y then 0 else f v)).sum + f x + f y := by
  rw [← sum_scale L h x hx (f x), ← sum_scale L h y hy (f y),
    ← sum_add, ← sum_add]
  apply congrArg List.sum
  apply List.map_eq_map_iff.mpr
  intro v _
  by_cases ha : v = x
  · subst v; simp [hne]
  by_cases hb : v = y
  · subst v; simp [ha]
  simp [ha,hb]

/-- `lem:incidence` Ordinary frequencies split into first uses and excess uses. -/
theorem ordinary_excess (L : List α) (Q : List (Quartet α)) (x y : α) (g : Active L Q x y) :
    4 * Q.length + 2 = L.length + excess L Q x y + occurrences x Q + occurrences y Q := by
  have hs := split_sum L g.nodup x y g.first g.second g.distinct (fun v => occurrences v Q)
  have ht := total_incidence L Q g.nodup g.valid g.listed
  have hu := split_sum L g.nodup x y g.first g.second g.distinct (fun _ => 1)
  have hunits : (L.map (fun _ => 1)).sum = L.length := by simp
  rw [hunits] at hu
  have he : (L.map (fun v => if v = x ∨ v = y then 0 else occurrences v Q)).sum =
      (L.map (fun v => if v = x ∨ v = y then 0 else 1)).sum + excess L Q x y := by
    unfold excess
    rw [← sum_add]
    apply congrArg List.sum
    apply List.map_eq_map_iff.mpr
    intro v hv
    have hp : 0 < occurrences v Q := by
      obtain ⟨q,hq,hv'⟩ := g.used v hv
      exact List.countP_pos_iff.mpr ⟨q,hq,decide_eq_true hv'⟩
    split <;> omega
  omega

/-- `lem:incidence` Excess, overlap and imbalance decompose the slack exactly. -/
theorem frequency_identity (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) :
    L.length + excess L Q x y + 4 * overlap Q x y +
      3 * (max (occurrences x Q) (occurrences y Q) - min (occurrences x Q) (occurrences y Q)) =
      6 * max (occurrences x Q) (occurrences y Q) + 2 := by
  have ht := ordinary_excess L Q x y g
  have hs := cover_incidence Q x y g.covered
  omega

/-- `lem:incidence` Joint frequency bounds the number of active taxa. -/
theorem joint_bound (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) :
    L.length ≤ 6 * max (occurrences x Q) (occurrences y Q) + 2 ∧
      slack L Q x y ≥ excess L Q x y + 4 * overlap Q x y := by
  have h := frequency_identity L Q x y g
  unfold slack
  omega

omit [DecidableEq α] in
private theorem sum_bound (L : List α) (f g : α → Nat) (k : Nat)
    (h : ∀ v ∈ L, f v ≤ k * g v) : (L.map f).sum ≤ k * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons v vs ih =>
    have hv := h v List.mem_cons_self
    have ht := ih (fun w hw => h _ (List.mem_cons_of_mem _ hw))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

/-- `thm:core` The reduced label count is at most excess plus two. -/
theorem kernel_taxa_bound (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) : (coreTaxa L Q x y).length ≤ excess L Q x y + 2 := by
  let f : α → Nat := fun v => if retain Q x y v then 1 else 0
  have hf (vs : List α) : (coreTaxa vs Q x y).length = (vs.map f).sum := by
    induction vs with
    | nil => rfl
    | cons a as ih =>
      unfold coreTaxa at ih ⊢
      cases hh : retain Q x y a <;> simp [hh, ih, f, Nat.add_comm]
  have hs := split_sum L g.nodup x y g.first g.second g.distinct f
  have hx : f x = 1 := by simp [f,retain]
  have hy : f y = 1 := by simp [f,retain]
  have hh : (L.map (fun v => if v = x ∨ v = y then 0 else f v)).sum ≤ 1 * excess L Q x y := by
    apply sum_bound
    intro v _
    by_cases hr : v = x ∨ v = y
    · simp [hr]
    · have ⟨hx',hy'⟩ := not_or.mp hr
      simp [f, retain, hx', hy']
      split <;> omega
  rw [hf]
  omega

private theorem ordinary_bound (L : List α) (Q : List (Quartet α)) (x y : α) :
    (L.map (fun v => if v = x ∨ v = y then 0 else occurrences v (core Q x y))).sum ≤
      2 * excess L Q x y := by
  apply sum_bound
  intro v _
  by_cases hr : v = x ∨ v = y
  · simp [hr]
  simp only [hr, ↓reduceIte]
  have hle : occurrences v (core Q x y) ≤ occurrences v Q :=
    List.Sublist.countP_le List.filter_sublist
  by_cases hh : 2 ≤ occurrences v Q
  · omega
  have hz : occurrences v (core Q x y) = 0 := by
    apply List.countP_eq_zero.mpr
    intro t ht hv
    have hk := (keep_iff ..).mp (List.mem_filter.mp ht).2 v (of_decide_eq_true hv)
    obtain ⟨hx,hy⟩ := not_or.mp hr
    simp [retain,hx,hy,hh] at hk
  omega

/-- `thm:core` The reduced record count is bounded by excess and overlap. -/
theorem kernel_record_bound (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) :
    3 * (core Q x y).length ≤ 2 * excess L Q x y + overlap Q x y := by
  have sub : core Q x y ⊆ Q := List.filter_sublist.subset
  have ht := total_incidence L (core Q x y) g.nodup (fun t ht => g.valid t (sub ht))
    (fun t ht => g.listed t (sub ht))
  have hc := cover_incidence (core Q x y) x y (fun t ht => g.covered t (sub ht))
  have hd : overlap (core Q x y) x y ≤ overlap Q x y :=
    List.Sublist.countP_le List.filter_sublist
  have hs := split_sum L g.nodup x y g.first g.second g.distinct
    (fun v => occurrences v (core Q x y))
  have he := ordinary_bound L Q x y
  omega

/-- `thm:core` The slack bounds both reduced sizes. -/
theorem kernel_size (L : List α) (Q : List (Quartet α)) (x y : α) (g : Active L Q x y) :
    (coreTaxa L Q x y).length ≤ slack L Q x y + 2 ∧
    3 * (core Q x y).length ≤ 2 * slack L Q x y := by
  have ht := kernel_taxa_bound L Q x y g
  have hr := kernel_record_bound L Q x y g
  have hs := (joint_bound L Q x y g).2
  omega

end SparseBirooted
