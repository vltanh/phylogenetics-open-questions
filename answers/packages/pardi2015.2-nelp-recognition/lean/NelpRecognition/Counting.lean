module

public import NelpRecognition.Defs

@[expose] public section

namespace NelpRecognition

theorem walkValid_append {α : Type*} (E : α → α → ℕ → Prop) {s u t : α}
    {p q : List (Arc α)} (hp : walkValid E s u p) (hq : walkValid E u t q) :
    walkValid E s t (p ++ q) := by
  induction p generalizing s with
  | nil =>
    have hs : s = u := hp
    subst s
    exact hq
  | cons e p ih =>
    rcases e with ⟨x, y, w⟩
    rcases hp with ⟨rfl, he, hp⟩
    exact ⟨rfl, he, ih hp⟩

theorem walkLength_append {α : Type*} (p q : List (Arc α)) :
    walkLength (p ++ q) = walkLength p + walkLength q := by
  induction p with
  | nil => simp [walkLength]
  | cons e p ih => rcases e with ⟨u, v, w⟩; simp [walkLength, ih, Nat.add_assoc]

/-- Common-prefix extension is injective and preserves equality of lengths.
    Consequently the general DAG recognizer needs only the root as source. -/
theorem root_only_iff {α : Type*} (E : α → α → ℕ → Prop) (r : α)
    (hr : RootReachable E r) : WalkNELP E ↔ RootWalkNELP E r := by
  constructor
  · intro h t p q hp hq heq
    exact h r t p q hp hq heq
  · intro h s t p q hp hq heq
    obtain ⟨commonPath, hprefix⟩ := hr s
    have hpaths := h t (commonPath ++ p) (commonPath ++ q)
      (walkValid_append E hprefix hp) (walkValid_append E hprefix hq)
      (by simp [walkLength_append, heq])
    exact List.append_cancel_left hpaths

theorem histogram_append (xs ys : List ℕ) (d : ℕ) :
    histogram (xs ++ ys) d = histogram xs d + histogram ys d := by
  induction xs with
  | nil => simp [histogram]
  | cons x xs ih => simp [histogram, ih, Nat.add_assoc]

theorem histogram_shift (xs : List ℕ) (w d : ℕ) :
    histogram (xs.map fun x => x + w) d =
      if w ≤ d then histogram xs (d - w) else 0 := by
  induction xs with
  | nil => simp [histogram]
  | cons x xs ih =>
    by_cases hw : w ≤ d
    · have he : x + w = d ↔ x = d - w := by omega
      simp [histogram, ih, hw, he]
    · have he : x + w ≠ d := by omega
      simp [histogram, ih, hw, he]

theorem histogram_extensions (f : ℕ → List ℕ) (es : List (ℕ × ℕ)) (d : ℕ) :
    histogram (es.flatMap fun e => (f e.1).map fun x => x + e.2) d =
      contributions (fun v t => histogram (f v) t) es d := by
  induction es with
  | nil => simp [histogram, contributions]
  | cons e es ih =>
    simp [contributions, histogram_append, histogram_shift, ih]

theorem histogram_base (v d : ℕ) : histogram (baseWeights v) d = baseCount v d := by
  by_cases hv : v = 0 <;> by_cases hd : d = 0 <;>
    simp [baseWeights, baseCount, histogram, hv, hd] <;> omega

theorem histogram_recurrence (ins : Incoming) (fuel v d : ℕ) :
    histogram (pathWeights ins (fuel + 1) v) d = baseCount v d +
      contributions (fun u t => histogram (pathWeights ins fuel u) t) (ins v) d := by
  rw [pathWeights, histogram_append, histogram_base, histogram_extensions]

theorem cap_add (x y : ℕ) : cap (cap x + cap y) = cap (x + y) := by
  unfold cap
  omega

theorem cap_idempotent (x : ℕ) : cap (cap x) = cap x := by
  unfold cap
  omega

theorem cap_eq_two_iff (x : ℕ) : cap x = 2 ↔ 2 ≤ x := by
  unfold cap
  omega

theorem cappedContributions_correct (f g : ℕ → ℕ → ℕ)
    (h : ∀ v d, f v d = cap (g v d)) (es : List (ℕ × ℕ)) (d : ℕ) :
    cappedContributions f es d = cap (contributions g es d) := by
  induction es with
  | nil => simp [cappedContributions, contributions, cap]
  | cons e es ih =>
    by_cases hw : e.2 ≤ d
    · simp [cappedContributions, contributions, hw, ih, h, cap_add]
    · simp [cappedContributions, contributions, hw, ih, cap_idempotent]

/-- The actual saturated recurrence preserves collision counts exactly. -/
theorem cappedCount_correct (ins : Incoming) (fuel v d : ℕ) :
    cappedCount ins fuel v d = cap (histogram (pathWeights ins fuel v) d) := by
  induction fuel generalizing v d with
  | zero =>
    rw [cappedCount, pathWeights, histogram_base]
    unfold baseCount cap
    split_ifs <;> decide
  | succ fuel ih =>
    rw [cappedCount, histogram_recurrence,
      cappedContributions_correct _ _ (fun u t => ih u t)]
    have hb : cap (baseCount v d) = baseCount v d := by
      unfold baseCount cap
      split_ifs <;> decide
    simpa only [hb] using
      (cap_add (baseCount v d)
        (contributions (fun u t => histogram (pathWeights ins fuel u) t) (ins v) d))

theorem collision_test_correct (ins : Incoming) (fuel v d : ℕ) :
    cappedCount ins fuel v d = 2 ↔ 2 ≤ histogram (pathWeights ins fuel v) d := by
  rw [cappedCount_correct, cap_eq_two_iff]

theorem ordered_root_empty (ins : Incoming) (h : Ordered ins) : ins 0 = [] := by
  cases he : ins 0 with
  | nil => rfl
  | cons e es =>
    have hx := h 0 e (by simp [he])
    omega

theorem pathWeights_stable (ins : Incoming) (h : Ordered ins) (fuel v : ℕ)
    (hv : v ≤ fuel) : pathWeights ins (fuel + 1) v = pathWeights ins fuel v := by
  induction fuel generalizing v with
  | zero =>
    have hv0 : v = 0 := by omega
    subst v
    simp [pathWeights, ordered_root_empty ins h]
  | succ fuel ih =>
    change baseWeights v ++ (ins v).flatMap (fun e =>
        (pathWeights ins (fuel + 1) e.1).map fun d => d + e.2) =
      baseWeights v ++ (ins v).flatMap (fun e =>
        (pathWeights ins fuel e.1).map fun d => d + e.2)
    congr 1
    apply List.flatMap_congr
    intro e he
    have he' := h v e he
    rw [ih e.1 (by omega)]

/-- Topological vertex index is sufficient fuel; larger unrollings add no walks. -/
theorem pathWeights_complete (ins : Incoming) (h : Ordered ins) (fuel v : ℕ)
    (hv : v ≤ fuel) : pathWeights ins fuel v = pathWeights ins v v := by
  induction fuel generalizing v with
  | zero =>
    have : v = 0 := by omega
    subst v
    rfl
  | succ fuel ih =>
    by_cases hv' : v ≤ fuel
    · rw [pathWeights_stable ins h fuel v hv', ih v hv']
    · have : v = fuel + 1 := by omega
      subst v
      rfl

theorem pathWeights_length_bound (ins : Incoming) (W : ℕ)
    (hw : ∀ v e, e ∈ ins v → e.2 ≤ W) (fuel v d : ℕ)
    (hd : d ∈ pathWeights ins fuel v) : d ≤ fuel * W := by
  induction fuel generalizing v d with
  | zero =>
    by_cases hv : v = 0
    · simp [pathWeights, baseWeights, hv] at hd
      subst d
      simp
    · simp [pathWeights, baseWeights, hv] at hd
  | succ fuel ih =>
    simp only [pathWeights, List.mem_append] at hd
    rcases hd with hb | he
    · have : d = 0 := by
        by_cases hv : v = 0
        · simpa [baseWeights, hv] using hb
        · simp [baseWeights, hv] at hb
      omega
    · obtain ⟨e, hoption, shifted⟩ := List.mem_flatMap.mp he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp shifted
      have hx' := ih e.1 x hx
      have he' := hw v e hoption
      nlinarith

end NelpRecognition
