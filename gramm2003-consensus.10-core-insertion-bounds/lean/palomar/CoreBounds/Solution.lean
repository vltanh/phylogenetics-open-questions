module
public import CoreBounds.Main
public import CoreBounds.Realization

/-! # Matching proof applications; uncompiled draft -/
@[expose] public section
namespace CoreBoundsChallenge
open CoreBounds
open scoped BigOperators

theorem minimum_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) (a : α) :
    minimum f ≤ f a := by
  exact CoreBounds.minimum_le (α := α) (f := f) (a := a)

theorem minimum_attained {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) :
    ∃ a, f a = minimum f := by
  exact CoreBounds.minimum_attained (α := α) (f := f)

theorem minimum_mono {α : Type*} [Fintype α] [Nonempty α]
    (f g : α → ℚ) (h : ∀ a, f a ≤ g a) : minimum f ≤ minimum g := by
  exact CoreBounds.minimum_mono (α := α) (f := f) (g := g) (h := h)

theorem conditional_lower {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) (p : CoreProfile ι) :
    conditionalBound center w p.central ≤ profileCost center w p := by
  exact CoreBounds.conditional_lower (ι := ι) (center := center) (w := w) (p := p)

theorem conditional_attained {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) (t : Fin 3) :
    ∃ p : CoreProfile ι, p.central = t ∧
      profileCost center w p = conditionalBound center w t := by
  exact CoreBounds.conditional_attained (ι := ι) (center := center) (w := w) (t := t)

theorem four_core_lower {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) (p : CoreProfile ι) :
    coreBound center w ≤ profileCost center w p := by
  exact CoreBounds.four_core_lower (ι := ι) (center := center) (w := w) (p := p)

theorem four_core_attained {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) :
    ∃ p : CoreProfile ι, profileCost center w p = coreBound center w := by
  exact CoreBounds.four_core_attained (ι := ι) (center := center) (w := w)

theorem normalized_nonnegative {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℚ) (a : α) : 0 ≤ normalized f a := by
  exact CoreBounds.normalized_nonnegative (α := α) (f := f) (a := a)

theorem normalization_identity {σ α : Type*} [Fintype σ] [Fintype α]
    [Nonempty α] (w : σ → α → ℚ) (p : σ → α) :
    totalCost w p = independentCost w + totalCost (fun q => normalized (w q)) p := by
  exact CoreBounds.normalization_identity (σ := σ) (α := α) (w := w) (p := p)

theorem exclusion_sound {ι σ : Type*} [Fintype ι] [Fintype σ]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ)
    (p : CoreProfile ι) (remainder : σ → ℚ) (base budget : ℚ) (t : Fin 3)
    (hnonneg : ∀ q, 0 ≤ remainder q)
    (hfeasible : base + profileCost center w p + ∑ q, remainder q ≤ budget)
    (hcut : budget < base + conditionalBound center w t) : p.central ≠ t := by
  exact CoreBounds.exclusion_sound (ι := ι) (σ := σ) (center := center) (w := w) (p := p) (remainder := remainder) (base := base) (budget := budget) (t := t) (hnonneg := hnonneg) (hfeasible := hfeasible) (hcut := hcut)

theorem finite_penalty_excludes {σ : Type*} [Fintype σ] [DecidableEq σ]
    (cost : σ → ℚ) (budget : ℚ) (q : σ)
    (hnonneg : ∀ s, 0 ≤ cost s) (hpenalty : budget < cost q) :
    budget < ∑ s, cost s := by
  exact CoreBounds.finite_penalty_excludes (σ := σ) (cost := cost) (budget := budget) (q := q) (hnonneg := hnonneg) (hpenalty := hpenalty)

theorem independent_insertions_exact {κ ι ε : Type*}
    [Fintype κ] [Nonempty κ] [Fintype ι] [Fintype ε] [Nonempty ε]
    (core : κ → ℚ) (localCost : ι → κ → ε → ℚ) :
    ∃ k : κ, ∃ e : ι → ε,
      (core k + ∑ i, localCost i k (e i)) =
        minimum (fun k => core k + ∑ i, minimum (localCost i k)) ∧
      ∀ k' (e' : ι → ε),
        minimum (fun k => core k + ∑ i, minimum (localCost i k)) ≤
          core k' + ∑ i, localCost i k' (e' i) := by
  exact CoreBounds.independent_insertions_exact (κ := κ) (ι := ι) (ε := ε) (core := core) (localCost := localCost)

theorem example_arm_table : ∀ t : Fin 3, ∀ e : Fin 5,
    armCost (fun _ : Unit => exampleArm) () t e =
      (![![5,2,3,15,15], ![12,15,17,7,17], ![12,17,14,7,12]] :
        Fin 3 → Fin 5 → ℚ) t e := by
  exact CoreBounds.example_arm_table

theorem example_arm_minimum (t : Fin 3) :
    minimum (armCost (fun _ : Unit => exampleArm) () t) =
      if t = 0 then 2 else 7 := by
  exact CoreBounds.example_arm_minimum (t := t)

theorem example_conditional {ι : Type*} [Fintype ι] (M : ℚ) (t : Fin 3) :
    conditionalBound (fun s => if s = 0 then 0 else M)
      (fun _ : ι => exampleArm) t =
      if t = 0 then 2 * (Fintype.card ι : ℚ) else M + 7 * (Fintype.card ι : ℚ) := by
  exact CoreBounds.example_conditional (ι := ι) (M := M) (t := t)

theorem example_exact {ι : Type*} [Fintype ι] (M : ℚ) (hM : 0 ≤ M) :
    coreBound (fun s => if s = 0 then 0 else M)
      (fun _ : ι => exampleArm) = 2 * (Fintype.card ι : ℚ) := by
  exact CoreBounds.example_exact (ι := ι) (M := M) (hM := hM)

theorem selected_mono {α : Type*} [DecidableEq α]
    (C D Q : Finset α) (hCD : C ⊆ D) (hQ : selected C Q) : selected D Q := by
  exact CoreBounds.selected_mono (α := α) (C := C) (D := D) (Q := Q) (hCD := hCD) (hQ := hQ)

theorem core_hierarchy {α τ : Type*} [DecidableEq α]
    [Fintype τ] [Nonempty τ] (supports : Finset (Finset α))
    (cost : τ → Finset α → ℚ) (C D : Finset α)
    (hCD : C ⊆ D) (hnonneg : ∀ t Q, 0 ≤ cost t Q) :
    selectedOptimum supports cost C ≤ selectedOptimum supports cost D := by
  exact CoreBounds.core_hierarchy (α := α) (τ := τ) (supports := supports) (cost := cost) (C := C) (D := D) (hCD := hCD) (hnonneg := hnonneg)

theorem full_core_exact {α τ : Type*} [DecidableEq α]
    [Fintype τ] [Nonempty τ] (supports : Finset (Finset α))
    (cost : τ → Finset α → ℚ) (U : Finset α)
    (hsub : ∀ Q ∈ supports, Q ⊆ U) :
    selectedOptimum supports cost U = minimum (fun t => ∑ Q ∈ supports, cost t Q) := by
  exact CoreBounds.full_core_exact (α := α) (τ := τ) (supports := supports) (cost := cost) (U := U) (hsub := hsub)

theorem replacement_injective {α : Type*} [DecidableEq α]
    (K : Finset α) (a b x y : α)
    (ha : a ∈ K) (hb : b ∈ K) (hx : x ∉ K) (hy : y ∉ K)
    (heq : replacement K a x = replacement K b y) : a = b ∧ x = y := by
  exact CoreBounds.replacement_injective (α := α) (K := K) (a := a) (b := b) (x := x) (y := y) (ha := ha) (hb := hb) (hx := hx) (hy := hy) (heq := heq)

theorem replacement_not_center {α : Type*} [DecidableEq α]
    (K : Finset α) (a x : α) (ha : a ∈ K) (hx : x ∉ K) :
    replacement K a x ≠ K := by
  exact CoreBounds.replacement_not_center (α := α) (K := K) (a := a) (x := x) (ha := ha) (hx := hx)

theorem update_neighborhood_count (outside : ℕ) :
    Fintype.card (Option (Fin 4 × Fin outside)) = 4 * outside + 1 := by
  exact CoreBounds.update_neighborhood_count (outside := outside)

theorem selected_sum_update_locality {α τ : Type*} [DecidableEq α]
    (supports : Finset (Finset α)) (C K : Finset α)
    (cost newCost : τ → Finset α → ℚ) (t : τ)
    (houtside : ¬ selected C K)
    (hunchanged : ∀ Q, Q ≠ K → cost t Q = newCost t Q) :
    (∑ Q ∈ supports, if selected C Q then cost t Q else 0) =
      ∑ Q ∈ supports, if selected C Q then newCost t Q else 0 := by
  exact CoreBounds.selected_sum_update_locality (α := α) (τ := τ) (supports := supports) (C := C) (K := K) (cost := cost) (newCost := newCost) (t := t) (houtside := houtside) (hunchanged := hunchanged)

theorem prune_graft {α : Type*} (keep : α → Bool) (xs : List α)
    (t u : BTree α) (ht : prune keep t = some u) :
    prune keep (graft xs t) = some (graft (xs.filter keep) u) := by
  exact CoreBounds.prune_graft (α := α) (keep := keep) (xs := xs) (t := t) (u := u) (ht := ht)

theorem prune_decorate {α : Type*} (keep : α → Bool)
    (t : BTree α) (bucket : List Bool → List α) (ht : allLeaves keep t) :
    prune keep (decorate bucket t) =
      some (decorate (fun p => (bucket p).filter keep) t) := by
  exact CoreBounds.prune_decorate (α := α) (keep := keep) (t := t) (bucket := bucket) (ht := ht)

theorem simultaneous_restriction {α : Type*} (keep : α → Bool)
    (t : BTree α) (bucket single : List Bool → List α)
    (ht : allLeaves keep t)
    (hfilter : ∀ p, (bucket p).filter keep = single p) :
    prune keep (decorate bucket t) = some (decorate single t) := by
  exact CoreBounds.simultaneous_restriction (α := α) (keep := keep) (t := t) (bucket := bucket) (single := single) (ht := ht) (hfilter := hfilter)

theorem node_paths_count {α : Type*} (t : BTree α) :
    (nodePaths t).length + 1 = 2 * leafCount t := by
  exact CoreBounds.node_paths_count (α := α) (t := t)

theorem prune_composes {α : Type*} (keep₁ keep₂ : α → Bool) (t : BTree α) :
    (prune keep₁ t).bind (prune keep₂) =
      prune (fun a => keep₁ a && keep₂ a) t := by
  exact CoreBounds.prune_composes (α := α) (keep₁ := keep₁) (keep₂ := keep₂) (t := t)

theorem allLeaves_mono {α : Type*} (p q : α → Bool) (t : BTree α)
    (h : ∀ a, p a = true → q a = true) (ht : allLeaves p t) : allLeaves q t := by
  exact CoreBounds.allLeaves_mono (α := α) (p := p) (q := q) (t := t) (h := h) (ht := ht)

theorem filter_core_or_eq {α : Type*} [DecidableEq α] (core : α → Bool)
    (x : α) (xs : List α) (h : ∀ y ∈ xs, core y = false) :
    xs.filter (fun y => core y || decide (y = x)) =
      xs.filter (fun y => decide (y = x)) := by
  exact CoreBounds.filter_core_or_eq (α := α) (core := core) (x := x) (xs := xs) (h := h)

theorem one_outside_restriction {α : Type*} [DecidableEq α]
    (core : α → Bool) (t : BTree α) (bucket : List Bool → List α) (x : α)
    (ht : allLeaves core t) (hb : ∀ p y, y ∈ bucket p → core y = false) :
    prune (fun y => core y || decide (y = x)) (decorate bucket t) =
      some (decorate (fun p => (bucket p).filter (fun y => decide (y = x))) t) := by
  exact CoreBounds.one_outside_restriction (α := α) (core := core) (t := t) (bucket := bucket) (x := x) (ht := ht) (hb := hb)

theorem literal_quintet_table : ∀ t : Fin 3, ∀ e : Fin 5, ∀ a : Fin 4,
    observedCode (localSyntax t e)
      (armLabels a 0) (armLabels a 1) (armLabels a 2) (armLabels a 3) =
        quintetCode t e a := by
  exact CoreBounds.literal_quintet_table

theorem literal_center_preserved : ∀ t : Fin 3, ∀ e : Fin 5,
    observedCode (localSyntax t e) 0 1 2 3 = t := by
  exact CoreBounds.literal_center_preserved

theorem eq_filter_of_not_mem {α : Type*} [DecidableEq α]
    (x : α) (xs : List α) (hx : x ∉ xs) :
    xs.filter (fun y => decide (y = x)) = [] := by
  exact CoreBounds.eq_filter_of_not_mem (α := α) (x := x) (xs := xs) (hx := hx)

theorem eq_filter_of_nodup {α : Type*} [DecidableEq α]
    (x : α) (xs : List α) (hnd : xs.Nodup) (hx : x ∈ xs) :
    xs.filter (fun y => decide (y = x)) = [x] := by
  exact CoreBounds.eq_filter_of_nodup (α := α) (x := x) (xs := xs) (hnd := hnd) (hx := hx)

theorem double_filter_eq {α : Type*} [DecidableEq α]
    (x : α) (xs : List α) (p : α → Bool) :
    (xs.filter p).filter (fun y => decide (y = x)) =
      if p x then xs.filter (fun y => decide (y = x)) else [] := by
  exact CoreBounds.double_filter_eq (α := α) (x := x) (xs := xs) (p := p)

theorem placement_bucket_filter {α : Type*} [DecidableEq α]
    (outside : List α) (loc : α → List Bool) (x : α)
    (hnd : outside.Nodup) (hx : x ∈ outside) (p : List Bool) :
    (placementBucket outside loc p).filter (fun y => decide (y = x)) =
      singleBucket x (loc x) p := by
  exact CoreBounds.placement_bucket_filter (α := α) (outside := outside) (loc := loc) (x := x) (hnd := hnd) (hx := hx) (p := p)

theorem decorate_empty {α : Type*} (t : BTree α) :
    decorate (fun _ => []) t = t := by
  exact CoreBounds.decorate_empty (α := α) (t := t)

theorem decorate_single {α : Type*} (x : α) (p : List Bool) (t : BTree α) :
    decorate (singleBucket x p) t = insertAt x p t := by
  exact CoreBounds.decorate_single (α := α) (x := x) (p := p) (t := t)

theorem placement_restriction {α : Type*} [DecidableEq α]
    (core : α → Bool) (t : BTree α) (outside : List α)
    (loc : α → List Bool) (x : α)
    (ht : allLeaves core t) (hout : ∀ y ∈ outside, core y = false)
    (hnd : outside.Nodup) (hx : x ∈ outside) :
    prune (fun y => core y || decide (y = x))
      (decorate (placementBucket outside loc) t) = some (insertAt x (loc x) t) := by
  exact CoreBounds.placement_restriction (α := α) (core := core) (t := t) (outside := outside) (loc := loc) (x := x) (ht := ht) (hout := hout) (hnd := hnd) (hx := hx)

theorem prune_graft_forbidden {α : Type*} (keep : α → Bool)
    (xs : List α) (t : BTree α) (h : ∀ x ∈ xs, keep x = false) :
    prune keep (graft xs t) = prune keep t := by
  exact CoreBounds.prune_graft_forbidden (α := α) (keep := keep) (xs := xs) (t := t) (h := h)

theorem prune_decorate_forbidden {α : Type*} (keep : α → Bool)
    (t : BTree α) (bucket : List Bool → List α)
    (h : ∀ p x, x ∈ bucket p → keep x = false) :
    prune keep (decorate bucket t) = prune keep t := by
  exact CoreBounds.prune_decorate_forbidden (α := α) (keep := keep) (t := t) (bucket := bucket) (h := h)

theorem prune_eq_none {α : Type*} [DecidableEq α] (x : α) (t : BTree α)
    (ht : allLeaves (fun y => decide (y ≠ x)) t) :
    prune (fun y => decide (y = x)) t = none := by
  exact CoreBounds.prune_eq_none (α := α) (x := x) (t := t) (ht := ht)

theorem inserted_label_unique {α : Type*} [DecidableEq α]
    (x : α) (t : BTree α) (p : List Bool)
    (ht : allLeaves (fun y => decide (y ≠ x)) t) (hp : p ∈ nodePaths t) :
    prune (fun y => decide (y = x)) (insertAt x p t) = some (.leaf x) := by
  exact CoreBounds.inserted_label_unique (α := α) (x := x) (t := t) (p := p) (ht := ht) (hp := hp)

theorem placement_outside_unique {α : Type*} [DecidableEq α]
    (core : α → Bool) (t : BTree α) (outside : List α)
    (loc : α → List Bool) (x : α)
    (ht : allLeaves core t) (hout : ∀ y ∈ outside, core y = false)
    (hnd : outside.Nodup) (hx : x ∈ outside) (hp : loc x ∈ nodePaths t) :
    prune (fun y => decide (y = x)) (decorate (placementBucket outside loc) t) =
      some (.leaf x) := by
  exact CoreBounds.placement_outside_unique (α := α) (core := core) (t := t) (outside := outside) (loc := loc) (x := x) (ht := ht) (hout := hout) (hnd := hnd) (hx := hx) (hp := hp)

theorem placement_unique {α : Type*} [DecidableEq α]
    (C : Finset α) (t : BTree α) (outside : List α) (loc : α → List Bool)
    (ht : allLeaves (fun y => decide (y ∈ C)) t) (hu : UniqueOn t C)
    (hout : ∀ y ∈ outside, y ∉ C) (hnd : outside.Nodup)
    (hp : ∀ y ∈ outside, loc y ∈ nodePaths t) :
    UniqueOn (decorate (placementBucket outside loc) t) (C ∪ outside.toFinset) := by
  exact CoreBounds.placement_unique (α := α) (C := C) (t := t) (outside := outside) (loc := loc) (ht := ht) (hu := hu) (hout := hout) (hnd := hnd) (hp := hp)

theorem placement_objective {α : Type*} [DecidableEq α]
    (core : α → Bool) (t : BTree α) (outside : List α) (loc : α → List Bool)
    (cost : α → Option (BTree α) → ℚ)
    (ht : allLeaves core t) (hout : ∀ y ∈ outside, core y = false)
    (hnd : outside.Nodup) :
    (∑ x ∈ outside.toFinset, cost x (prune (fun y => core y || decide (y = x))
      (decorate (placementBucket outside loc) t))) =
    ∑ x ∈ outside.toFinset, cost x (some (insertAt x (loc x) t)) := by
  exact CoreBounds.placement_objective (α := α) (core := core) (t := t) (outside := outside) (loc := loc) (cost := cost) (ht := ht) (hout := hout) (hnd := hnd)

end CoreBoundsChallenge
