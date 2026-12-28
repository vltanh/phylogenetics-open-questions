import BalancedCycles.Routing
import BalancedCycles.Stability

namespace BalancedCycles

open scoped BigOperators

variable {α G : Type*} [DecidableEq α] [AddCommGroup G] [DecidableEq G]

private theorem filtered_charge_zero (g : α → G) (b : α → Bool) (l : List α)
    (hl : wordCharge g l = 0) (hc : cyclicCross (l.map b) = 0) :
    wordCharge g (l.filter b) = 0 := by
  rcases cyclicCross_zero_uniform (l.map b) hc with hf | ht
  · have he : l.filter b = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      have h := hf (b a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
      simpa using h
    simp [he]
  · have he : l.filter b = l := by
      apply List.filter_eq_self.mpr
      intro a ha
      have h := ht (b a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
      simpa using h
    simpa [he] using hl

private theorem small_cross_charge_zero (g : α → G) (b : α → Bool)
    (C : Cover α) (hb : Balanced g C) (hc : closedCross b C < 2) :
    wordCharge g (C.flatten.filter b) = 0 := by
  induction C with
  | nil => rfl
  | cons l C ih =>
      have hb₁ : wordCharge g l = 0 := hb l (by simp)
      have hb₂ : Balanced g C := fun u hu => hb u (List.mem_cons_of_mem _ hu)
      have hsum : cyclicCross (l.map b) + closedCross b C < 2 := hc
      have hzero : cyclicCross (l.map b) = 0 := by
        rcases cyclicCross_zero_or_two_le (l.map b) with h | h
        · exact h
        · omega
      have htail : closedCross b C < 2 := by omega
      simp only [List.flatten_cons, List.filter_append, wordCharge_append,
        filtered_charge_zero g b l hb₁ hzero, ih hb₂ htail, add_zero]

private theorem filter_sublist_perm (L A : List α) (hL : L.Nodup) (hA : A.Nodup)
    (hsub : ∀ a ∈ A, a ∈ L) : (L.filter (fun a => decide (a ∈ A))).Perm A := by
  apply (List.perm_ext_iff_of_nodup (hL.filter _) hA).mpr
  intro a
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨hsub a h, h⟩⟩

/-- A balanced cycle cover crosses every nonzero-charge cut at least twice. -/
theorem balanced_cover_cut_lower (g : α → G) (t : Tree α) (ht : t.Good)
    (C : Cover α) (hb : Balanced g C) (hv : Covers t.leaves C)
    {e : List α × ℝ} (he : e ∈ t.edges) (hz : wordCharge g e.1 ≠ 0) :
    2 ≤ crossCount e.1 C := by
  by_contra hn
  have hs : closedCross (fun a => decide (a ∈ e.1)) C < 2 := by
    rw [closedCross_eq_crossCount]
    omega
  have hzero := small_cross_charge_zero g (fun a => decide (a ∈ e.1)) C hb hs
  have hperm : (C.flatten.filter (fun a => decide (a ∈ e.1))).Perm e.1 :=
    (hv.filter _).trans (filter_sublist_perm t.leaves e.1 ht
      (edge_leaves_nodup t ht he) (edge_leaves_subset t he))
  have heq : wordCharge g (C.flatten.filter (fun a => decide (a ∈ e.1))) =
      wordCharge g e.1 := (hperm.map g).sum_eq
  exact hz (heq.symm.trans hzero)

theorem score_mul (p q : α → α → ℝ) (C : Cover α) :
    score (fun x y => p x y * q x y) C = score p C * score q C := by
  exact List.prod_map_mul

private theorem prod_indicator (r : ℝ) {β : Type*} (b : β → Bool) (L : List β) :
    (L.map (fun x => if b x then r else 1)).prod = r ^ L.countP b := by
  induction L with
  | nil => simp
  | cons a L ih =>
      cases h : b a <;> simp [h, ih, pow_succ, mul_comm]

/-- Expanding the literal pair products counts traversal of each tree cut. -/
theorem score_edge_expansion (E : List (List α × ℝ)) (C : Cover α) :
    score (pairCorr E) C = (E.map fun e => e.2 ^ crossCount e.1 C).prod := by
  induction E with
  | nil => simp [pairCorr, score]
  | cons e E ih =>
      have he : pairCorr (e :: E) =
          fun x y => (if separates e.1 x y then e.2 else 1) * pairCorr E x y := by
        funext x y
        simp [pairCorr]
      rw [he, score_mul, ih]
      have hf : score (fun x y => if separates e.1 x y then e.2 else 1) C =
          e.2 ^ crossCount e.1 C :=
        prod_indicator e.2 (fun a : α × α => separates e.1 a.1 a.2) (coverArcs C)
      simp [hf]

private theorem map_prod_nonneg {β : Type*} (L : List β) (f : β → ℝ)
    (h : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_nonneg (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem map_prod_le {β : Type*} (L : List β) (f h : β → ℝ)
    (hf : ∀ x ∈ L, 0 ≤ f x) (hle : ∀ x ∈ L, f x ≤ h x) :
    (L.map f).prod ≤ (L.map h).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
      have hft := fun x hx => hf x (List.mem_cons_of_mem _ hx)
      have hlt := fun x hx => hle x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.prod_cons]
      exact mul_le_mul (hle a (by simp)) (ih hft hlt)
        (map_prod_nonneg L f hft) ((hf a (by simp)).trans (hle a (by simp)))

private theorem flow_square (g : α → G) (E : List (List α × ℝ)) :
    (E.map fun e => if wordCharge g e.1 = 0 then (1 : ℝ) else e.2 ^ 2).prod =
      (flow g E) ^ 2 := by
  induction E with
  | nil => simp [flow]
  | cons e E ih =>
      unfold flow at ih
      by_cases hz : wordCharge g e.1 = 0 <;> simp [flow, hz, ih, mul_pow]

theorem flow_nonneg (g : α → G) (t : Tree α) (hw : t.UnitWeights) :
    0 ≤ flow g t.edges := by
  apply map_prod_nonneg
  intro e he
  by_cases h : wordCharge g e.1 = 0 <;> simp [h, (hw e he).1]

theorem pairCorr_nonneg (t : Tree α) (hw : t.UnitWeights) (x y : α) :
    0 ≤ pairCorr t.edges x y := by
  apply map_prod_nonneg
  intro e he
  cases h : separates e.1 x y <;> simp [h, (hw e he).1]

/-- Every admissible cover gives a score bounded above by the squared flow coordinate. -/
theorem score_le_flow_sq (g : α → G) (t : Tree α) (ht : t.Good) (hw : t.UnitWeights)
    (C : Cover α) (hb : Balanced g C) (hv : Covers t.leaves C) :
    score (pairCorr t.edges) C ≤ (flow g t.edges) ^ 2 := by
  rw [score_edge_expansion, ← flow_square]
  apply map_prod_le
  · intro e he
    exact pow_nonneg (hw e he).1 _
  · intro e he
    obtain ⟨h0, h1⟩ := hw e he
    by_cases hz : wordCharge g e.1 = 0
    · simpa [hz] using pow_le_one₀ (n := crossCount e.1 C) h0 h1
    · simpa [hz] using pow_le_pow_of_le_one h0 h1
        (balanced_cover_cut_lower g t ht C hb hv he hz)

/-- The literal recursively built cover attains the upper bound; no optimizer is assumed. -/
theorem routed_score (g : α → G) (t : Tree α) (ht : t.Good) (hg : t.charge g = 0) :
    score (pairCorr t.edges) (route g t).1 = (flow g t.edges) ^ 2 := by
  rw [score_edge_expansion, ← flow_square]
  congr 1
  apply List.map_congr_left
  intro e he
  rw [(route_realizes g t ht hg).2.2 e he]
  by_cases hz : wordCharge g e.1 = 0 <;> simp [hz]

/-- Main reconstruction theorem, valid at weights zero and one. -/
theorem balanced_cycle_reconstruction (g : α → G) (t : Tree α)
    (ht : t.Good) (hw : t.UnitWeights) (hg : t.charge g = 0) :
    IsGreatest {z : ℝ | ∃ C : Cover α, Balanced g C ∧ Covers t.leaves C ∧
      score (pairCorr t.edges) C = z} ((flow g t.edges) ^ 2) := by
  refine ⟨?_, ?_⟩
  · exact ⟨(route g t).1, (route_realizes g t ht hg).1,
      (route_realizes g t ht hg).2.1, routed_score g t ht hg⟩
  · rintro z ⟨C, hb, hv, rfl⟩
    exact score_le_flow_sq g t ht hw C hb hv

end BalancedCycles
