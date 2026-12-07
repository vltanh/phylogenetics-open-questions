module

public import WindowGaps.Defs

@[expose] public section

open scoped BigOperators

namespace WindowGapsChallenge

noncomputable section

theorem mask_gap_count {α : Type*} (row : List (Option α)) (word : List α)
    (recover : row.filterMap id = word) :
    (row.filter (fun entry => entry.isNone)).length = row.length - word.length := by
  subst word
  induction row with
  | nil => rfl
  | cons x row ih =>
    have hLen : (row.filterMap id).length ≤ row.length := List.length_filterMap_le _ _
    cases x <;> simp at ih hLen ⊢ <;> omega

private theorem addCost_assoc (x y z : Option ℝ) :
    addCost (addCost x y) z = addCost x (addCost y z) := by
  cases x <;> cases y <;> cases z <;> simp [addCost, add_assoc]

private def finalCost (gap : ℕ → Option ℝ) (base : ℕ → ℕ → ℝ)
    (col used : ℕ) (step : Bool) : Option ℝ :=
  if step then some (base col used) else gap col

private theorem maskCost_snoc (gap : ℕ → Option ℝ) (base : ℕ → ℕ → ℝ)
    (path : List Bool) (b : Bool) (col used : ℕ) :
    maskCost gap base (path ++ [b]) col used =
      addCost (maskCost gap base path col used)
        (finalCost gap base (col + path.length + 1) (used + path.count true + b.toNat) b) := by
  induction path generalizing col used with
  | nil =>
    cases b <;> cases h : finalCost gap base (col + 1) (used + 1) true <;>
      simp [maskCost, finalCost, addCost] at h ⊢
    all_goals split <;> rfl
  | cons a tail ih =>
    cases a <;>
      simp [maskCost, ih, addCost_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private def minimum (values : Set ℝ) (result : Option ℝ) : Prop :=
  match result with
  | none => ∀ x, x ∉ values
  | some x => x ∈ values ∧ ∀ y ∈ values, x ≤ y

private def translate (values : Set ℝ) (edge : Option ℝ) : Set ℝ :=
  {z | ∃ x y, x ∈ values ∧ edge = some y ∧ z = x + y}

private theorem minimum_shift {values : Set ℝ} {r edge : Option ℝ}
    (h : minimum values r) : minimum (translate values edge) (addCost r edge) := by
  cases edge with
  | none =>
    cases r <;> simp [minimum, translate, addCost]
  | some edge =>
    cases r with
    | none =>
      rintro z ⟨x, _, hx, _, _⟩
      exact h x hx
    | some value =>
      refine ⟨⟨value, edge, h.1, rfl, rfl⟩, ?_⟩
      rintro z ⟨x, y, hx, he, rfl⟩
      have : edge = y := Option.some.inj he
      subst y
      exact add_le_add_left (h.2 x hx) _

private theorem minimum_union {A B : Set ℝ} {x y : Option ℝ}
    (hx : minimum A x) (hy : minimum B y) : minimum (A ∪ B) (minCost x y) := by
  cases x with
  | none =>
    cases y with
    | none =>
      rintro t (ha | hb)
      · exact hx t ha
      · exact hy t hb
    | some y =>
      refine ⟨Or.inr hy.1, ?_⟩
      rintro t (ha | hb)
      · exact (hx t ha).elim
      · exact hy.2 t hb
  | some x =>
    cases y with
    | none =>
      refine ⟨Or.inl hx.1, ?_⟩
      rintro t (ha | hb)
      · exact hx.2 t ha
      · exact (hy t hb).elim
    | some y =>
      change minimum (A ∪ B) (some (min x y))
      refine ⟨?_, ?_⟩
      · rcases le_total x y with h | h
        · exact Or.inl (by simpa [min_eq_left h] using hx.1)
        · exact Or.inr (by simpa [min_eq_right h] using hy.1)
      · rintro t (ha | hb)
        · exact (min_le_left _ _).trans (hx.2 t ha)
        · exact (min_le_right _ _).trans (hy.2 t hb)

private def rowValues (gap : ℕ → Option ℝ) (base : ℕ → ℕ → ℝ) (u v : ℕ) : Set ℝ :=
  {x | ∃ path : List Bool, (path.length = u + v ∧ path.count true = u) ∧
    maskCost gap base path 0 0 = some x}

private def rowBranch (gap : ℕ → Option ℝ) (base : ℕ → ℕ → ℝ) (u v : ℕ) (b : Bool) : Set ℝ :=
  if b then
    if 0 < u then translate (rowValues gap base (u - 1) v) (some (base (u + v) u)) else ∅
  else
    if 0 < v then translate (rowValues gap base u (v - 1)) (gap (u + v)) else ∅

private theorem member_row_branch (gap : ℕ → Option ℝ) (base : ℕ → ℕ → ℝ)
    (u v : ℕ) (b : Bool) (x : ℝ) :
    x ∈ rowBranch gap base u v b ↔
      ∃ path : List Bool, ((path ++ [b]).length = u + v ∧ (path ++ [b]).count true = u) ∧
        maskCost gap base (path ++ [b]) 0 0 = some x := by
  cases b <;> simp only [rowBranch, Bool.false_eq_true, if_false, if_true]
  · by_cases hv : 0 < v
    · rw [if_pos hv]
      constructor
      · rintro ⟨a, c, ⟨path, ⟨hl, hc⟩, hw⟩, he, rfl⟩
        refine ⟨path, ⟨by simp; omega, by simpa using hc⟩, ?_⟩
        rw [maskCost_snoc, hw]
        have hcol : path.length + 1 = u + v := by omega
        simp [finalCost, hcol, he, addCost]
      · rintro ⟨path, ⟨hl, hc⟩, hw⟩
        simp at hl hc
        rw [maskCost_snoc] at hw
        have hcol : path.length + 1 = u + v := by omega
        simp [finalCost, hcol] at hw
        cases hp : maskCost gap base path 0 0 <;> cases he : gap (u + v) <;>
          simp [hp, he, addCost] at hw
        next a c => exact ⟨a, c, ⟨path, ⟨by omega, hc⟩, hp⟩, rfl, hw.symm⟩
    · rw [if_neg hv]
      refine ⟨by simp, ?_⟩
      rintro ⟨path, ⟨hl, hc⟩, _⟩
      simp at hl hc
      have hcnt := List.count_le_length (a := true) (l := path)
      omega
  · by_cases hu : 0 < u
    · rw [if_pos hu]
      constructor
      · rintro ⟨a, c, ⟨path, ⟨hl, hc⟩, hw⟩, he, rfl⟩
        have hcol : path.length + 1 = u + v := by omega
        have hcount : path.count true + 1 = u := by omega
        refine ⟨path, ⟨by simpa using hcol, by simpa using hcount⟩, ?_⟩
        rw [maskCost_snoc, hw]
        simp [finalCost, hcol, hcount, ← Option.some.inj he, addCost]
      · rintro ⟨path, ⟨hl, hc⟩, hw⟩
        simp at hl hc
        rw [maskCost_snoc] at hw
        simp [finalCost, hl, hc] at hw
        cases hp : maskCost gap base path 0 0 <;> simp [hp, addCost] at hw
        next a => exact ⟨a, base (u + v) u, ⟨path, ⟨by omega, by omega⟩, hp⟩, rfl, hw.symm⟩
    · rw [if_neg hu]
      refine ⟨by simp, ?_⟩
      rintro ⟨path, ⟨_, hc⟩, _⟩
      simp at hc
      omega

private theorem row_values_split (gap : ℕ → Option ℝ) (base : ℕ → ℕ → ℝ)
    (u v : ℕ) (h : 0 < u + v) :
    rowValues gap base u v = rowBranch gap base u v false ∪ rowBranch gap base u v true := by
  ext x
  constructor
  · rintro ⟨path, hs, hc⟩
    have hn : path ≠ [] := by rintro rfl; simp at hs; omega
    have hsnoc : ∃ front b, path = front ++ [b] :=
      List.reverseRecOn path (fun hn => (hn rfl).elim) (fun front b _ _ => ⟨front, b, rfl⟩) hn
    obtain ⟨front, b, rfl⟩ := hsnoc
    cases b
    · exact Or.inl ((member_row_branch gap base u v false x).mpr ⟨front, hs, hc⟩)
    · exact Or.inr ((member_row_branch gap base u v true x).mpr ⟨front, hs, hc⟩)
  · rintro (hl | hr)
    · obtain ⟨path, hp⟩ := (member_row_branch gap base u v false x).mp hl
      exact ⟨path ++ [false], hp⟩
    · obtain ⟨path, hp⟩ := (member_row_branch gap base u v true x).mp hr
      exact ⟨path ++ [true], hp⟩

theorem rowDP_optimum (gap : ℕ → Option ℝ) (base : ℕ → ℕ → ℝ) (u v : ℕ) :
    minimumOf (fun path : List Bool => path.length = u + v ∧ path.count true = u)
      (fun path => maskCost gap base path 0 0) (rowDP gap base u v) := by
  have hMin (u v : ℕ) : minimum (rowValues gap base u v) (rowDP gap base u v) := by
    induction total : u + v using Nat.strong_induction_on generalizing u v with
    | ind total ih =>
      cases u with
      | zero =>
        cases v with
        | zero =>
          rw [rowDP]
          refine ⟨⟨[], ⟨rfl, rfl⟩, rfl⟩, ?_⟩
          rintro y ⟨path, ⟨hlen, _⟩, he⟩
          have : path = [] := List.eq_nil_of_length_eq_zero hlen
          subst path
          simp [maskCost] at he
          exact he.le
        | succ v =>
          have hPrev := ih v (by omega) 0 v (by simp)
          have hStep := minimum_shift (edge := gap (v + 1)) hPrev
          rw [row_values_split gap base 0 (v + 1) (by omega), rowDP]
          simpa [rowBranch] using hStep
      | succ u =>
        cases v with
        | zero =>
          have hPrev := ih u (by omega) u 0 (by simp)
          have hStep := minimum_shift (edge := some (base (u + 1) (u + 1))) hPrev
          rw [row_values_split gap base (u + 1) 0 (by omega), rowDP]
          simpa [rowBranch] using hStep
        | succ v =>
          have hLeft := minimum_shift (edge := gap (u + v + 2))
            (ih (u + 1 + v) (by omega) (u + 1) v rfl)
          have hRight := minimum_shift (edge := some (base (u + v + 2) (u + 1)))
            (ih (u + (v + 1)) (by omega) u (v + 1) rfl)
          rw [row_values_split gap base (u + 1) (v + 1) (by omega), rowDP]
          have hIndex : u + 1 + (v + 1) = u + v + 2 := by omega
          simpa [rowBranch, hIndex] using minimum_union hLeft hRight
  have h := hMin u v
  cases hr : rowDP gap base u v with
  | none =>
    rw [hr] at h
    intro path hp
    cases hc : maskCost gap base path 0 0 with
    | none => exact hc
    | some value => exact (h value ⟨path, hp, hc⟩).elim
  | some value =>
    rw [hr] at h
    exact ⟨h.1, fun path other hp hc => h.2 other ⟨path, hp, hc⟩⟩

private theorem masks_sound (u v : ℕ) (path : List Bool) (h : path ∈ masks u v) :
    path.length = u + v ∧ path.count true = u := by
  induction total : u + v using Nat.strong_induction_on generalizing u v path with
  | ind total ih =>
    cases u with
    | zero =>
      cases v with
      | zero =>
        have hp : path = [] := by simpa [masks] using h
        subst path
        simp_all
      | succ v =>
        rw [masks, List.mem_map] at h
        obtain ⟨front, hm, rfl⟩ := h
        obtain ⟨hl, hc⟩ := ih v (by omega) 0 v front hm (by simp)
        exact ⟨by simpa [hl] using total, by simp [hc]⟩
    | succ u =>
      cases v with
      | zero =>
        rw [masks, List.mem_map] at h
        obtain ⟨front, hm, rfl⟩ := h
        obtain ⟨hl, hc⟩ := ih u (by omega) u 0 front hm (by simp)
        simp [hl, hc, total]
      | succ v =>
        simp only [masks, List.mem_append, List.mem_map] at h
        rcases h with ⟨front, hm, rfl⟩ | ⟨front, hm, rfl⟩
        · obtain ⟨hl, hc⟩ := ih (u + 1 + v) (by omega) (u + 1) v front hm rfl
          exact ⟨by simp; omega, by simpa using hc⟩
        · obtain ⟨hl, hc⟩ := ih (u + (v + 1)) (by omega) u (v + 1) front hm rfl
          exact ⟨by simp; omega, by simp [hc]⟩

private theorem pathWeight_snoc (gap : ℕ → ℝ) (base : ℕ → ℕ → ℝ)
    (path : List Bool) (b : Bool) (col used : ℕ) :
    pathWeight gap base (path ++ [b]) col used =
      pathWeight gap base path col used *
        (if b then base (col + path.length + 1) (used + path.count true + 1)
          else gap (col + path.length + 1)) := by
  induction path generalizing col used with
  | nil => cases b <;> simp [pathWeight]
  | cons a tail ih =>
    cases a <;>
      simp [pathWeight, ih, mul_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem sum_weight_snoc (gap : ℕ → ℝ) (base : ℕ → ℕ → ℝ)
    (u v : ℕ) (b : Bool) :
    (((masks u v).map (fun path => path ++ [b])).map
      (fun path => pathWeight gap base path 0 0)).sum =
      ((masks u v).map (fun path => pathWeight gap base path 0 0)).sum *
        (if b then base (u + v + 1) (u + 1) else gap (u + v + 1)) := by
  let w := if b then base (u + v + 1) (u + 1) else gap (u + v + 1)
  have hl : ((masks u v).map (fun path => pathWeight gap base (path ++ [b]) 0 0)) =
      (masks u v).map (fun path => pathWeight gap base path 0 0 * w) := by
    apply List.map_congr_left
    intro xs hm
    obtain ⟨hLen, hCount⟩ := masks_sound u v xs hm
    simp [pathWeight_snoc, w, hLen, hCount]
  rw [List.map_map]
  change ((masks u v).map (fun path => pathWeight gap base (path ++ [b]) 0 0)).sum = _
  rw [hl]
  change ((masks u v).map (fun path => pathWeight gap base path 0 0 * w)).sum =
    ((masks u v).map (fun path => pathWeight gap base path 0 0)).sum * w
  generalize masks u v = xs
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_mul]

theorem forward_partition (gap : ℕ → ℝ) (base : ℕ → ℕ → ℝ) (u v : ℕ) :
    forward gap base u v =
      ((masks u v).map (fun path => pathWeight gap base path 0 0)).sum := by
  induction total : u + v using Nat.strong_induction_on generalizing u v with
  | ind total ih =>
    cases u with
    | zero =>
      cases v with
      | zero => simp [forward, masks, pathWeight]
      | succ v =>
        rw [forward, masks, sum_weight_snoc, ih v (by omega) 0 v (by simp)]
        simp
    | succ u =>
      cases v with
      | zero =>
        rw [forward, masks, sum_weight_snoc, ih u (by omega) u 0 (by simp)]
        simp
      | succ v =>
        rw [forward, masks, List.map_append, List.sum_append, sum_weight_snoc, sum_weight_snoc,
          ih (u + 1 + v) (by omega) (u + 1) v rfl, ih (u + (v + 1)) (by omega) u (v + 1) rfl]
        simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem pathWeight_append (gap : ℕ → ℝ) (base : ℕ → ℕ → ℝ)
    (front back : List Bool) (col used : ℕ) :
    pathWeight gap base (front ++ back) col used =
      pathWeight gap base front col used *
        pathWeight gap base back (col + front.length) (used + front.count true) := by
  induction front generalizing col used with
  | nil => simp [pathWeight]
  | cons first rest ih =>
    cases first <;> simp [pathWeight, ih, mul_assoc, Nat.add_left_comm, Nat.add_comm]

theorem prescribed_gap_path_weight (gap : ℕ → ℝ) (base : ℕ → ℕ → ℝ)
    (front back : List Bool) :
    pathWeight gap base (front ++ false :: back) 0 0 =
      pathWeight gap base front 0 0 * gap (front.length + 1) *
        pathWeight gap base back (front.length + 1) (front.count true) := by
  rw [pathWeight_append]
  simp [pathWeight, mul_assoc]

private theorem minimum_fold {S : Type*} (steps : List S) (values : S → Set ℝ)
    (result : S → Option ℝ) (h : ∀ s ∈ steps, minimum (values s) (result s)) :
    minimum {x | ∃ s ∈ steps, x ∈ values s} ((steps.map result).foldr minCost none) := by
  induction steps with
  | nil => simp [minimum]
  | cons step steps ih =>
    have hHead := h step List.mem_cons_self
    have hTail := ih (fun s hs => h s (List.mem_cons_of_mem step hs))
    have he : {x | ∃ s ∈ step :: steps, x ∈ values s} =
        values step ∪ {x | ∃ s ∈ steps, x ∈ values s} := by
      ext x
      constructor
      · rintro ⟨s, hs, hx⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · exact Or.inl hx
        · exact Or.inr ⟨s, hs, hx⟩
      · rintro (hs | ⟨s, hs, hx⟩)
        · exact ⟨step, List.mem_cons_self, hs⟩
        · exact ⟨s, List.mem_cons_of_mem step hs, hx⟩
    rw [he, List.map_cons, List.foldr_cons]
    exact minimum_union hHead hTail

private theorem blockUsed_snoc {h : ℕ} (path : List (Fin h → Bool)) (step : Fin h → Bool)
    (used : Fin h → ℕ) :
    blockUsed (path ++ [step]) used = advances (blockUsed path used) step := by
  simp [blockUsed, List.foldl_append]

private theorem blockCost_snoc {α : Type*} {h : ℕ} (model : BlockModel α h)
    (path : List (Fin h → Bool)) (step : Fin h → Bool) (col : ℕ) (used : Fin h → ℕ) :
    blockPathCost model (path ++ [step]) col used =
      addCost (blockPathCost model path col used)
        (blockEdge model (col + path.length + 1) (blockUsed path used) step) := by
  induction path generalizing col used with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero, blockPathCost, blockUsed,
      List.foldl_nil]
    generalize blockEdge model (col + 1) used step = edge
    cases edge <;> simp [addCost]
  | cons first rest ih =>
    simp [blockPathCost, ih, addCost_assoc, blockUsed, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private def blockValues {α : Type*} {h : ℕ} (model : BlockModel α h) (col : ℕ)
    (used : Fin h → ℕ) : Set ℝ :=
  {x | ∃ path, (path.length = col ∧ blockUsed path (fun _ => 0) = used) ∧
    blockPathCost model path 0 (fun _ => 0) = some x}

private def blockBranch {α : Type*} {h : ℕ} (model : BlockModel α h) (col : ℕ)
    (used : Fin h → ℕ) (step : Fin h → Bool) : Set ℝ :=
  if ∀ i, step i = true → 0 < used i then
    translate (blockValues model col (preceding used step))
      (blockEdge model (col + 1) (preceding used step) step)
  else ∅

private theorem member_block_branch {α : Type*} {h : ℕ} (model : BlockModel α h)
    (col : ℕ) (used : Fin h → ℕ) (step : Fin h → Bool) (x : ℝ) :
    x ∈ blockBranch model col used step ↔
      ∃ front, (front.length = col ∧
        blockUsed (front ++ [step]) (fun _ => 0) = used) ∧
        blockPathCost model (front ++ [step]) 0 (fun _ => 0) = some x := by
  have hadv (start : Fin h → ℕ) (hr : advances start step = used) :
      (∀ i, step i = true → 0 < used i) ∧ start = preceding used step := by
    constructor
    · intro i hi
      have h := congrFun hr i
      simp [advances, hi] at h
      omega
    · funext i
      have h := congrFun hr i
      cases hi : step i <;> simp [advances, preceding, hi] at h ⊢ <;> omega
  unfold blockBranch
  by_cases hs : ∀ i, step i = true → 0 < used i
  · rw [if_pos hs]
    constructor
    · rintro ⟨a, b, ⟨front, ⟨hLen, hUsed⟩, hVal⟩, hEdge, rfl⟩
      refine ⟨front, ⟨hLen, ?_⟩, ?_⟩
      · rw [blockUsed_snoc, hUsed]
        funext i
        cases hi : step i <;> simp [advances, preceding, hi]
        have h := hs i hi
        omega
      · rw [blockCost_snoc, hLen, hUsed, hVal]
        simpa [hEdge, addCost]
    · rintro ⟨front, ⟨hlen, hUsed⟩, hVal⟩
      rw [blockUsed_snoc] at hUsed
      have hp := (hadv _ hUsed).2
      rw [blockCost_snoc, hlen, hp] at hVal
      cases h1 : blockPathCost model front 0 (fun _ => 0) <;>
        cases h2 : blockEdge model (col + 1) (preceding used step) step <;>
        simp [h1, h2, addCost] at hVal
      next a b => exact ⟨a, b, ⟨front, ⟨hlen, hp⟩, h1⟩, rfl, hVal.symm⟩
  · rw [if_neg hs]
    refine ⟨by simp, ?_⟩
    rintro ⟨front, ⟨_, hUsed⟩, _⟩
    rw [blockUsed_snoc] at hUsed
    exact (hs (hadv _ hUsed).1).elim

theorem blockDP_optimum {α : Type*} {h : ℕ} (model : BlockModel α h) (width : ℕ) :
    minimumOf
      (fun path : List (Fin h → Bool) =>
        path.length = width ∧
          blockUsed path (fun _ => 0) = (fun i => (model.words i).length))
      (fun path => blockPathCost model path 0 (fun _ => 0))
      (blockDP model width (fun i => (model.words i).length)) := by
  have hMin (w : ℕ) (used : Fin h → ℕ) :
      minimum (blockValues model w used) (blockDP model w used) := by
    induction w generalizing used with
    | zero =>
      rw [blockDP]
      split
      · next hu =>
        subst used
        refine ⟨⟨[], ⟨rfl, rfl⟩, rfl⟩, ?_⟩
        rintro x ⟨path, ⟨hl, _⟩, hx⟩
        have : path = [] := List.eq_nil_of_length_eq_zero hl
        subst path
        simp [blockPathCost] at hx
        exact hx.le
      · next hu =>
        rintro x ⟨path, ⟨hl, he⟩, _⟩
        have : path = [] := List.eq_nil_of_length_eq_zero hl
        subst path
        exact hu he.symm
    | succ w ih =>
      let steps := (Finset.univ : Finset (Fin h → Bool)).toList
      have hEq : blockValues model (w + 1) used =
          {x | ∃ step ∈ steps, x ∈ blockBranch model w used step} := by
        ext x
        constructor
        · rintro ⟨path, ⟨hLen, hUsed⟩, hCost⟩
          have hn : path ≠ [] := by rintro rfl; simp at hLen
          have hsnoc : ∃ front step, path = front ++ [step] :=
            List.reverseRecOn path (fun hn => (hn rfl).elim) (fun front step _ _ => ⟨front, step, rfl⟩) hn
          obtain ⟨front, step, rfl⟩ := hsnoc
          exact ⟨step, by simp [steps], (member_block_branch model w used step x).mpr
            ⟨front, ⟨by simpa using hLen, hUsed⟩, hCost⟩⟩
        · rintro ⟨step, _, hs⟩
          obtain ⟨front, ⟨hLen, hUsed⟩, hCost⟩ := (member_block_branch model w used step x).mp hs
          exact ⟨front ++ [step], ⟨by simp [hLen], hUsed⟩, hCost⟩
      rw [hEq, blockDP]
      apply minimum_fold
      intro step _
      unfold blockBranch
      split
      · exact minimum_shift (ih _)
      · simp [minimum]
  let used : Fin h → ℕ := fun i => (model.words i).length
  have hh := hMin width used
  change minimumOf _ _ (blockDP model width used)
  cases he : blockDP model width used with
  | none =>
    rw [he] at hh
    intro path hp
    change blockPathCost model path 0 (fun _ => 0) = none
    cases hc : blockPathCost model path 0 (fun _ => 0) with
    | none => rfl
    | some x => exact (hh x ⟨path, hp, hc⟩).elim
  | some x =>
    rw [he] at hh
    exact ⟨hh.1, fun path other hp hc => hh.2 other ⟨path, hp, hc⟩⟩

theorem entropy_factor_exact {α : Type*} [Fintype α] (c : α → ℕ) (scale : ℕ)
    (positive : 0 < (∑ a, c a)) (divides : (∑ a, c a) ∣ scale) :
    Real.rpow 2 ((scale : ℝ) * baseEntropy c) =
      ((∑ a, (c a : ℝ)) ^ scale) /
        (∏ a, (c a : ℝ) ^ (c a * (scale / (∑ b, c b)))) := by
  let n := ∑ a, c a
  let m := scale / n
  have hn : 0 < (n : ℝ) := by exact_mod_cast positive
  have hNat : n * m = scale := Nat.mul_div_cancel' divides
  have hScale : (scale : ℝ) = (n : ℝ) * (m : ℝ) := by exact_mod_cast hNat.symm
  let factors : α → ℝ := fun a => (c a : ℝ) ^ (c a * m)
  have hFactor (a : α) : 0 < factors a := by
    by_cases hc : c a = 0
    · simp [factors, hc]
    · have h : 0 < (c a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
      exact pow_pos h _
  have hNpow : 0 < (n : ℝ) ^ scale := pow_pos hn _
  have hDprod : 0 < ∏ a, factors a := Finset.prod_pos fun a _ => hFactor a
  have hRatio : 0 < ((n : ℝ) ^ scale) / (∏ a, factors a) := div_pos hNpow hDprod
  have hNreal : ∑ a, (c a : ℝ) = (n : ℝ) := by simp [n]
  rw [hNreal]
  change (2 : ℝ) ^ ((scale : ℝ) * baseEntropy c) = (n : ℝ) ^ scale / ∏ a, factors a
  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hRatio]
  congr 1
  rw [Real.logb_div hNpow.ne' hDprod.ne', Real.logb_pow,
    Real.logb_prod _ _ (fun a _ => (hFactor a).ne')]
  have hTerm (a : α) :
      -((scale : ℝ) * (((c a : ℝ) / n) * Real.logb 2 ((c a : ℝ) / n))) =
        (c a : ℝ) * (m : ℝ) * Real.logb 2 n - Real.logb 2 (factors a) := by
    by_cases hc : c a = 0
    · simp [factors, hc]
    · have hca : (c a : ℝ) ≠ 0 := by exact_mod_cast hc
      rw [Real.logb_div hca hn.ne', show factors a = (c a : ℝ) ^ (c a * m) from rfl,
        Real.logb_pow, Nat.cast_mul, hScale]
      field_simp
      ring
  have hBase : baseEntropy c = -∑ a, ((c a : ℝ) / n) * Real.logb 2 ((c a : ℝ) / n) := by
    unfold baseEntropy
    rw [if_neg (Nat.ne_of_gt positive)]
  rw [hBase, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp_rw [hTerm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hNreal, hScale]

private theorem entropy_nonnegative {α : Type*} [Fintype α] (c : α → ℕ) :
    0 ≤ baseEntropy c := by
  let n := ∑ a, c a
  by_cases hn : n = 0
  · simp [baseEntropy, n, hn]
  · change 0 ≤ (if n = 0 then 0 else -∑ a, (c a : ℝ) / n * Real.logb 2 ((c a : ℝ) / n))
    rw [if_neg hn]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hLe (a : α) : c a ≤ n :=
      Finset.single_le_sum (f := c) (fun b _ => Nat.zero_le _) (Finset.mem_univ a)
    apply neg_nonneg.mpr
    apply Finset.sum_nonpos
    intro a _
    have hca : (c a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLe a
    have hp : 0 ≤ (c a : ℝ) / n := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hp
      (Real.logb_nonpos (by norm_num) hp ((div_le_one hn').mpr hca))

private theorem count_positive {α : Type*} [DecidableEq α] {r : ℕ}
    (col : Column α r) (a : α) : 0 < counts col a ↔ ∃ i, col i = some a := by
  simp [counts, Finset.card_pos, Finset.Nonempty]

private theorem entropy_column_zero {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (col : Column α r) : baseEntropy (counts col) = 0 ↔ pureColumn col := by
  let c := counts col
  let n := ∑ a, c a
  have hLe (a : α) : c a ≤ n :=
    Finset.single_le_sum (f := c) (fun b _ => Nat.zero_le _) (Finset.mem_univ a)
  by_cases hn : n = 0
  · constructor
    · intro _ i j a b hi _
      have hp := (count_positive col a).2 ⟨i, hi⟩
      change 0 < c a at hp
      have hna := hLe a
      omega
    · intro _
      simp [baseEntropy, c, n, hn]
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    let term := fun a => (c a : ℝ) / n * Real.logb 2 ((c a : ℝ) / n)
    have hTerm (a : α) : term a ≤ 0 := by
      have hca : (c a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLe a
      have hp : 0 ≤ (c a : ℝ) / n := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hp
        (Real.logb_nonpos (by norm_num) hp ((div_le_one hn').mpr hca))
    change (if n = 0 then 0 else -∑ a, term a) = 0 ↔ pureColumn col
    rw [if_neg hn, neg_eq_zero]
    constructor
    · intro hz i j a b hi hj
      by_contra hab
      have ha : 0 < c a := (count_positive col a).2 ⟨i, hi⟩
      have hb : 0 < c b := (count_positive col b).2 ⟨j, hj⟩
      have hn_ab : c a + c b ≤ n := by
        have h : ∑ x ∈ ({a, b} : Finset α), c x ≤ n := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        simpa [hab] using h
      have haa : (c a : ℝ) < (n : ℝ) := by exact_mod_cast (show c a < n by omega)
      have hp : 0 < (c a : ℝ) / n := by positivity
      have ht : term a < 0 :=
        mul_neg_of_pos_of_neg hp (Real.logb_neg (by norm_num) hp ((div_lt_one hn').mpr haa))
      have hsum : ∑ x ∈ (Finset.univ.erase a), term x ≤ 0 := Finset.sum_nonpos fun x _ => hTerm x
      have hcalc : (∑ x ∈ Finset.univ.erase a, term x) + term a = ∑ x, term x :=
        Finset.sum_erase_add _ _ (Finset.mem_univ _)
      linarith
    · intro hpure
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : c a = 0
      · simp [term, ha]
      · obtain ⟨i, hi⟩ := (count_positive col a).1 (Nat.pos_of_ne_zero ha)
        have hn_eq : n = c a := by
          apply Finset.sum_eq_single a
          · intro b _ hba
            by_contra hb
            obtain ⟨j, hj⟩ := (count_positive col b).1 (Nat.pos_of_ne_zero hb)
            exact hba (hpure j i b a hj hi)
          · simp
        simp [term, ← hn_eq, hn'.ne']

theorem entropy_zero_iff_unanimous {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (cols : List (Column α r)) :
    windowEntropy cols = 0 ↔ ∀ col ∈ cols, pureColumn col := by
  induction cols with
  | nil => simp [windowEntropy]
  | cons col cols ih =>
    have hnon (xs : List (Column α r)) : 0 ≤ windowEntropy xs := by
      induction xs with
      | nil => simp [windowEntropy]
      | cons x xs ih =>
        exact add_nonneg (entropy_nonnegative _) ih
    change baseEntropy (counts col) + windowEntropy cols = 0 ↔ _
    rw [add_eq_zero_iff_of_nonneg (entropy_nonnegative _) (hnon cols),
      entropy_column_zero, ih]
    simp

open Classical in
private def representative {α : Type*} {r : ℕ} (col : Column α r) : Option α :=
  if h : ∃ a, ∃ i, col i = some a then some (Classical.choose h) else none

private theorem representative_eq {α : Type*} {r : ℕ} (col : Column α r)
    (h : pureColumn col) (i : Fin r) (a : α) (hi : col i = some a) :
    representative col = some a := by
  have ht : ∃ a, ∃ i, col i = some a := ⟨a, i, hi⟩
  obtain ⟨j, hj⟩ := Classical.choose_spec ht
  simp [representative, ht, h j i _ _ hj hi]

private theorem projects_to_representatives {α : Type*} {r : ℕ}
    (cols : List (Column α r)) (h : ∀ col ∈ cols, pureColumn col) (i : Fin r) :
    (cols.filterMap (fun col => col i)).Sublist (cols.filterMap representative) := by
  induction cols with
  | nil => simp
  | cons col cols ih =>
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have hp := h col List.mem_cons_self
    cases hi : col i with
    | none =>
      cases hr : representative col with
      | none => simpa [hi, hr] using ht
      | some a => simpa [hi, hr] using ht.cons a
    | some a => simpa [hi, representative_eq col hp i a hi] using ht.cons_cons a

theorem zero_entropy_gives_supersequence {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (words : Fin r → List α) (width : ℕ) (allowEmpty : Bool)
    (cols : List (Column α r)) (hAligned : windowAlignment words width allowEmpty cols)
    (hEntropy : windowEntropy cols + rowPenalty words width = rowPenalty words width) :
    supersequence words width := by
  have hZero : windowEntropy cols = 0 := by linarith
  have hPure := (entropy_zero_iff_unanimous cols).mp hZero
  refine ⟨cols.filterMap representative, hAligned.1 ▸ List.length_filterMap_le _ _, ?_⟩
  intro i
  rw [← hAligned.2.1 i]
  exact projects_to_representatives cols hPure i

theorem singleton_trap_feasible : windowAlignment trapWords 3 false trapAlignment := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro _ col hc
    simp [trapAlignment] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨2, false, rfl⟩
    · exact ⟨0, false, rfl⟩
    · exact ⟨1, false, rfl⟩

theorem singleton_trap_pair_improves :
    0 < windowEntropy trapAlignment ∧
    ∃ cols, windowAlignment trapWords 3 false cols ∧
      cols.map (fun col => col (2 : Fin 3)) =
        trapAlignment.map (fun col => col (2 : Fin 3)) ∧ windowEntropy cols = 0 := by
  constructor
  · have hn : 0 ≤ windowEntropy trapAlignment :=
      add_nonneg (entropy_nonnegative _) (add_nonneg (entropy_nonnegative _)
        (add_nonneg (entropy_nonnegative _) le_rfl))
    refine lt_of_le_of_ne hn ?_
    intro he
    have hall := (entropy_zero_iff_unanimous trapAlignment).mp he.symm
    have h := hall (triple (some false) (some false) (some true)) (by simp [trapAlignment])
      0 2 false true rfl rfl
    cases h
  · let moved : List (Column Bool 3) :=
      [triple none (some false) (some false), triple none none (some true),
        triple (some false) (some false) none]
    refine ⟨moved, ⟨rfl, ?_, ?_⟩, rfl, ?_⟩
    · intro i
      fin_cases i <;> rfl
    · intro _ col hm
      simp [moved] at hm
      rcases hm with rfl | rfl | rfl
      · exact ⟨1, false, rfl⟩
      · exact ⟨2, true, rfl⟩
      · exact ⟨0, false, rfl⟩
    · apply (entropy_zero_iff_unanimous moved).mpr
      intro col hm
      simp [moved] at hm
      rcases hm with rfl | rfl | rfl <;> intro i j a b ha hb <;>
        fin_cases i <;> fin_cases j <;> simp [triple] at ha hb ⊢ <;> simp_all

end

end WindowGapsChallenge
