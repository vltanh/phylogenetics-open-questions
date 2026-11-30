import StarMST.Defs

/-!
Source-reviewed, UNCOMPILED draft. All proofs are explicit; no new axioms or
proof holes are used. Compilation and Palomar replay remain pending.
-/
namespace StarMST

open scoped BigOperators

variable {α : Type*}

lemma ultra_fourPoint {u : α → α → ℝ} (h : Ultrametric u) (a b c d : α) :
    u a b + u c d ≤ max (u a c + u b d) (u a d + u b c) := by
  have h₁ := h.strong a b c
  have h₂ := h.strong a b d
  have h₃ := h.strong c d a
  have h₄ := h.strong c d b
  rw [h.symmetry c b] at h₁
  rw [h.symmetry d b] at h₂
  rw [h.symmetry c a] at h₃
  rw [h.symmetry c b] at h₄
  simp only [le_max_iff] at h₁ h₂ h₃ h₄ ⊢
  by_cases hab : u a b ≤ u c d
  all_goals
    rcases h₁ with h₁ | h₁ <;>
      rcases h₂ with h₂ | h₂ <;>
      rcases h₃ with h₃ | h₃ <;>
      rcases h₄ with h₄ | h₄
  all_goals first | (left; linarith) | (right; linarith)

lemma ultra_triangle {u : α → α → ℝ} (h : Ultrametric u) (i j k : α) :
    u i j ≤ u i k + u k j := by
  refine le_trans (h.strong i j k) (max_le ?_ ?_)
  · linarith [h.nonnegative k j]
  · linarith [h.nonnegative i k]

lemma extend_tree {r : ℝ} (hr : 0 ≤ r) {u : α → α → ℝ}
    (hu : Ultrametric u) (hb : InRange r (2*r) u) : TreeMetric (extend r u) := by
  have hupp : ∀ i j, u i j ≤ r+r := by
    intro i j
    by_cases hij : i = j
    · subst j; rw [hu.diagonal]; linarith
    · have := (hb i j hij).2; linarith
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i; cases i <;> simp [extend, hu.diagonal]
  · intro i j; cases i <;> cases j <;> simp [extend, hu.symmetry]
  · intro i j; cases i <;> cases j <;> simp [extend, hr, hu.nonnegative]
  · intro i j k
    cases i <;> cases j <;> cases k
    · simp [extend]
    · simp only [extend]; linarith
    · simp only [extend]; linarith
    · rename_i j k
      have := hu.nonnegative k j
      simp only [extend]
      linarith
    · simp [extend]
    · rename_i i k
      have := hu.nonnegative i k
      simp only [extend]
      linarith
    · rename_i i j
      exact hupp i j
    · exact ultra_triangle hu _ _ _
  · intro a b c d
    cases a <;> cases b <;> cases c <;> cases d
    · simp [extend]
    · simp [extend]
    · simp [extend]
    · simpa [extend] using hupp _ _
    · simp [extend]
    · simp [extend, le_max_iff]
    · simp [extend, le_max_iff]
    · rename_i b c d
      simp only [extend]
      apply le_max_iff.mpr
      rcases le_max_iff.mp (hu.strong c d b) with h | h
      · right
        have he := hu.symmetry c b
        linarith
      · left; linarith
    · simp [extend]
    · simp [extend, le_max_iff]
    · simp [extend, le_max_iff]
    · rename_i a c d
      simp only [extend]
      apply le_max_iff.mpr
      rcases le_max_iff.mp (hu.strong c d a) with h | h
      · left
        have he := hu.symmetry c a
        linarith
      · right; linarith
    · simpa [extend] using hupp _ _
    · rename_i a b d
      simp only [extend]
      apply le_max_iff.mpr
      rcases le_max_iff.mp (hu.strong a b d) with h | h
      · right; linarith
      · left
        have he := hu.symmetry d b
        linarith
    · rename_i a b c
      simp only [extend]
      apply le_max_iff.mpr
      rcases le_max_iff.mp (hu.strong a b c) with h | h
      · left; linarith
      · right
        have he := hu.symmetry c b
        linarith
    · exact ultra_fourPoint hu _ _ _ _

/-- Paper Theorem 1, forward direction and exact inverse. -/
theorem star_feasible_iff {r : ℝ} (hr : 0 ≤ r)
    (t : Option α → Option α → ℝ) :
    StarFeasible r t ↔
      Ultrametric (restrict t) ∧ InRange r (2*r) (restrict t) ∧
        t = extend r (restrict t) := by
  constructor
  · rintro ⟨ht, hspoke, hc⟩
    have hsym : ∀ i, t (some i) none = r := by
      intro i; rw [ht.symmetry, hspoke]
    have hd : Dissimilarity (restrict t) :=
      ⟨fun i => ht.diagonal (some i),
       fun i j => ht.symmetry (some i) (some j),
       fun i j => ht.nonnegative (some i) (some j)⟩
    refine ⟨⟨hd, ?_⟩, ?_, ?_⟩
    · intro i j k
      have h := ht.fourPoint (some i) (some j) (some k) none
      simp only [hsym] at h
      change t (some i) (some j) ≤
        max (t (some i) (some k)) (t (some k) (some j))
      apply le_max_iff.mpr
      rcases le_max_iff.mp h with h | h
      · left; linarith
      · right
        have he := ht.symmetry (some j) (some k)
        linarith
    · intro i j hij
      refine ⟨hc i j hij, ?_⟩
      have h := ht.triangle (some i) (some j) none
      simpa [restrict, hspoke, hsym, two_mul] using h
    · funext i j
      cases i <;> cases j <;> simp [extend, restrict, ht.diagonal, hspoke, hsym]
  · rintro ⟨hu, hb, heq⟩
    have hf : StarFeasible r (extend r (restrict t)) := by
      refine ⟨extend_tree hr hu hb, ?_, ?_⟩
      · intro i; rfl
      · intro i j hij; exact (hb i j hij).1
    rw [← heq] at hf
    exact hf

/-- Paper Theorem 2(a): the star beats every loop-free parent assignment,
therefore every spanning tree, under precisely its cycle inequalities. -/
theorem star_parent_lower_bound [Fintype α] {r : ℝ} {u : α → α → ℝ}
    (h : StarCycle r u) (p : α → Option α) (hp : LoopFree p) :
    parentCost (extend r u) (fun _ => none) ≤ parentCost (extend r u) p := by
  apply Finset.sum_le_sum
  intro i _
  cases hpi : p i with
  | none => simp [extend, hpi]
  | some j =>
    have hij : i ≠ j := by
      intro e; subst j; exact hp i hpi
    simpa [extend, hpi] using h i j hij

/-- Paper Theorem 2(b): strict cycle inequalities make the star uniquely optimal. -/
theorem star_parent_strict [Fintype α] {r : ℝ} {u : α → α → ℝ}
    (h : ∀ i j, i ≠ j → r < u i j) (p : α → Option α)
    (hp : LoopFree p) (hne : p ≠ fun _ => none) :
    parentCost (extend r u) (fun _ => none) < parentCost (extend r u) p := by
  classical
  have hsome : ∃ i, p i ≠ none := by
    by_contra hn
    apply hne
    funext i
    by_contra hi
    exact hn ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hsome
  apply Finset.sum_lt_sum
  · intro j _
    cases hj : p j with
    | none => simp [extend, hj]
    | some k =>
      have hjk : j ≠ k := by intro e; subst k; exact hp j hj
      simpa [extend, hj] using le_of_lt (h j k hjk)
  · refine ⟨i, Finset.mem_univ i, ?_⟩
    cases hpi : p i with
    | none => exact (hi hpi).elim
    | some j =>
      have hij : i ≠ j := by intro e; subst j; exact hp i hpi
      simpa [extend, hpi] using h i j hij

/-- Paper Theorem 2(c): one violating edge gives an explicit improving tree. -/
theorem exchange_improves [Fintype α] [DecidableEq α]
    {r : ℝ} {u : α → α → ℝ} {i j : α} (hij : i ≠ j) (h : u i j < r) :
    let p : α → Option α := fun k => if k = i then some j else none
    LoopFree p ∧ parentCost (extend r u) p < parentCost (extend r u) (fun _ => none) := by
  dsimp
  constructor
  · intro k
    by_cases hki : k = i
    · subst k; simp [Ne.symm hij]
    · simp [hki]
  · have heq :
        parentCost (extend r u) (fun k => if k = i then some j else none) =
          parentCost (extend r u) (fun _ => none) + (u i j - r) := by
      unfold parentCost
      calc
        _ = ∑ k : α, (r + if k = i then u i j - r else 0) := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases hki : k = i
          · subst k; simp [extend] <;> ring
          · simp [hki, extend]
        _ = _ := by simp [Finset.sum_add_distrib, extend]
    linarith

/-- Paper Theorem 3: all fixed spokes contribute exactly zero fitting error. -/
theorem cost_extend [Fintype α] (r : ℝ) (w d u : α → α → ℝ) :
    cost (extendedWeights w) (extend r d) (extend r u) = cost w d u := by
  simp [cost, Fintype.sum_option, extendedWeights, extend]

lemma mapOff_ultrametric [DecidableEq α] {u : α → α → ℝ}
    (hu : Ultrametric u) {f : ℝ → ℝ} (hf : Monotone f)
    (hn : ∀ i j, i ≠ j → 0 ≤ f (u i j)) : Ultrametric (mapOff f u) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i; simp [mapOff]
  · intro i j
    by_cases hij : i = j
    · subst j; rfl
    · simp [mapOff, hij, Ne.symm hij, hu.symmetry]
  · intro i j
    by_cases hij : i = j
    · simp [mapOff, hij]
    · simpa [mapOff, hij] using hn i j hij
  · intro i j k
    by_cases hij : i = j
    · subst j
      rw [show mapOff f u i i = 0 by simp [mapOff]]
      by_cases hik : i = k
      · subst k; simp [mapOff]
      · have hm : 0 ≤ mapOff f u i k := by
          simpa [mapOff, hik] using hn i k hik
        exact le_trans hm (le_max_left _ _)
    by_cases hik : i = k
    · subst k; simp [mapOff, hij]
    by_cases hkj : k = j
    · subst k; simp [mapOff, hij]
    simp only [mapOff, if_neg hij, if_neg hik, if_neg hkj, le_max_iff]
    rcases le_max_iff.mp (hu.strong i j k) with h | h
    · exact Or.inl (hf h)
    · exact Or.inr (hf h)

lemma clip_monotone (lo hi : ℝ) : Monotone (clip lo hi) := by
  intro x y hxy
  exact max_le_max_left lo (min_le_min_left hi hxy)

lemma clip_bounds {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) :
    lo ≤ clip lo hi x ∧ clip lo hi x ≤ hi := by
  exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

lemma clip_sq_le {lo hi d x : ℝ} (hlo : lo ≤ d) (hhi : d ≤ hi) :
    (clip lo hi x - d)^2 ≤ (x-d)^2 := by
  by_cases hxlo : x ≤ lo
  · have hxhi : x ≤ hi := le_trans hxlo (le_trans hlo hhi)
    simp only [clip, min_eq_right hxhi, max_eq_left hxlo]
    have hprod := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hxlo)
    nlinarith [sq_nonneg (lo-x)]
  by_cases hhix : hi ≤ x
  · have hlohi : lo ≤ hi := le_trans hlo hhi
    simp only [clip, min_eq_left hhix, max_eq_right hlohi]
    have hprod := mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hhix)
    nlinarith [sq_nonneg (x-hi)]
  · have hlox : lo ≤ x := le_of_lt (lt_of_not_ge hxlo)
    have hxhi : x ≤ hi := le_of_lt (lt_of_not_ge hhix)
    simp [clip, min_eq_right hxhi, max_eq_right hlox]

/-- Paper Theorem 4: clipping preserves ultrametrics and never increases loss. -/
theorem clip_correct [Fintype α] [DecidableEq α]
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hord : lo ≤ hi)
    {w d u : α → α → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hd : Dissimilarity d) (hdata : InRange lo hi d) (hu : Ultrametric u) :
    Ultrametric (clipped lo hi u) ∧ InRange lo hi (clipped lo hi u) ∧
      cost w d (clipped lo hi u) ≤ cost w d u := by
  have hun : Ultrametric (clipped lo hi u) := by
    apply mapOff_ultrametric hu (clip_monotone lo hi)
    intro i j _
    exact le_trans hlo (clip_bounds hord (u i j)).1
  refine ⟨hun, ?_, ?_⟩
  · intro i j hij
    simpa [clipped, mapOff, hij] using clip_bounds hord (u i j)
  · apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hw i j)
    by_cases hij : i = j
    · subst j; simp [clipped, mapOff, hd.diagonal, hu.diagonal]
    · simpa [clipped, mapOff, hij] using
        clip_sq_le (hdata i j hij).1 (hdata i j hij).2

/-- Paper Theorem 5(a): positive affine changes preserve ultrametrics on a band. -/
theorem affine_ultrametric [DecidableEq α] {c s B : ℝ}
    (hc : 0 ≤ c) (hs : 0 < s) {u : α → α → ℝ}
    (hu : Ultrametric u) (hb : InRange 0 B u) :
    Ultrametric (affine c s u) ∧ InRange c (c+s*B) (affine c s u) := by
  constructor
  · apply mapOff_ultrametric hu
    · intro x y h
      exact add_le_add_right (mul_le_mul_of_nonneg_left h (le_of_lt hs)) c
    · intro i j _
      exact add_nonneg hc (mul_nonneg (le_of_lt hs) (hu.nonnegative i j))
  · intro i j hij
    have h := hb i j hij
    simp only [affine, mapOff, if_neg hij]
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (le_of_lt hs) h.1)
    · exact add_le_add_right (mul_le_mul_of_nonneg_left h.2 (le_of_lt hs)) c

/-- Paper Theorem 5(b): affine squared-loss scaling is exact. -/
theorem cost_affine [Fintype α] [DecidableEq α] (c s : ℝ)
    (w d u : α → α → ℝ) (hd : ∀ i, d i i = 0) (hu : ∀ i, u i i = 0) :
    cost w (affine c s d) (affine c s u) = s^2 * cost w d u := by
  unfold cost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j; simp [affine, mapOff, hd, hu]
  · simp only [affine, mapOff, if_neg hij]
    ring

/-- Paper Theorem 5(c): exact recovery, including the zero diagonal. -/
theorem recover_affine [DecidableEq α] (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (u : α → α → ℝ) (hu : ∀ i, u i i = 0) :
    recover c s (affine c s u) = u := by
  funext i j
  by_cases hij : i = j
  · subst j; simp [recover, mapOff, hu]
  · simp [recover, affine, mapOff, hij, hs]

/-- Paper Theorem 5(d): every ultrametric in the image band has a recovered preimage. -/
theorem recover_correct [DecidableEq α] {c s B : ℝ} (hs : 0 < s)
    {v : α → α → ℝ} (hv : Ultrametric v) (hb : InRange c (c+s*B) v) :
    Ultrametric (recover c s v) ∧ InRange 0 B (recover c s v) ∧
      affine c s (recover c s v) = v := by
  refine ⟨?_, ?_, ?_⟩
  · apply mapOff_ultrametric hv
    · intro x y h; exact div_le_div_of_nonneg_right (sub_le_sub_right h c) (le_of_lt hs)
    · intro i j hij
      exact div_nonneg (sub_nonneg.mpr (hb i j hij).1) (le_of_lt hs)
  · intro i j hij
    simp only [recover, mapOff, if_neg hij]
    refine ⟨div_nonneg (sub_nonneg.mpr (hb i j hij).1) (le_of_lt hs), ?_⟩
    apply (div_le_iff₀ hs).2
    have := (hb i j hij).2
    nlinarith
  · funext i j
    by_cases hij : i = j
    · subst j; simp [affine, recover, mapOff, hv.diagonal]
    · simp only [affine, recover, mapOff, if_neg hij]
      field_simp [ne_of_gt hs] <;> ring

/-- Paper Theorem 6: bounded and unbounded ultrametric fits have the same decision answer. -/
theorem clip_decision_iff [Fintype α] [DecidableEq α]
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hord : lo ≤ hi)
    {w d : α → α → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hd : Dissimilarity d) (hdata : InRange lo hi d) (K : ℝ) :
    (∃ u, Ultrametric u ∧ cost w d u ≤ K) ↔
      ∃ u, Ultrametric u ∧ InRange lo hi u ∧ cost w d u ≤ K := by
  constructor
  · rintro ⟨u, hu, hk⟩
    obtain ⟨hcu, hcb, hcost⟩ := clip_correct hlo hord hw hd hdata hu
    exact ⟨clipped lo hi u, hcu, hcb, le_trans hcost hk⟩
  · rintro ⟨u, hu, _, hk⟩; exact ⟨u, hu, hk⟩

/-- Paper Theorem 7: exact decision reduction, in both directions, for a whole band. -/
theorem bounded_star_decision_iff [Fintype α] [DecidableEq α]
    {r lo hi : ℝ} (hr : 0 ≤ r) (hrlo : r ≤ lo) (hlohi : lo ≤ hi) (hhir : hi ≤ 2*r)
    {w d : α → α → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hd : Dissimilarity d) (hdata : InRange lo hi d) (K : ℝ) :
    (∃ u, Ultrametric u ∧ InRange lo hi u ∧ cost w d u ≤ K) ↔
      ∃ t, StarFeasible r t ∧ cost (extendedWeights w) (extend r d) t ≤ K := by
  constructor
  · rintro ⟨u, hu, hb, hk⟩
    have hbr : InRange r (2*r) u := by
      intro i j hij
      exact ⟨le_trans hrlo (hb i j hij).1, le_trans (hb i j hij).2 hhir⟩
    refine ⟨extend r u, (star_feasible_iff hr _).2 ⟨hu, hbr, rfl⟩, ?_⟩
    simpa only [cost_extend] using hk
  · rintro ⟨t, ht, hk⟩
    obtain ⟨hu, _, heq⟩ := (star_feasible_iff hr t).1 ht
    obtain ⟨hcu, hcb, hc⟩ :=
      clip_correct (le_trans hr hrlo) hlohi hw hd hdata hu
    refine ⟨clipped lo hi (restrict t), hcu, hcb, le_trans hc ?_⟩
    rw [heq, cost_extend] at hk
    exact hk

lemma affine_data [DecidableEq α] {c s B : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) {d : α → α → ℝ}
    (hd : Dissimilarity d) (hb : InRange 0 B d) :
    Dissimilarity (affine c s d) ∧ InRange c (c+s*B) (affine c s d) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i; simp [affine, mapOff]
  · intro i j
    by_cases hij : i = j
    · subst j; rfl
    · simp [affine, mapOff, hij, Ne.symm hij, hd.symmetry]
  · intro i j
    by_cases hij : i = j
    · simp [affine, mapOff, hij]
    · simp only [affine, mapOff, if_neg hij]
      exact add_nonneg hc (mul_nonneg hs (hd.nonnegative i j))
  · intro i j hij
    have h := hb i j hij
    simp only [affine, mapOff, if_neg hij]
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hs h.1)
    · exact add_le_add_right (mul_le_mul_of_nonneg_left h.2 hs) c

/-- Paper Theorem 8: the affine transformation is an exact reduction on a band. -/
theorem affine_decision_iff [Fintype α] [DecidableEq α]
    {c s B : ℝ} (hc : 0 ≤ c) (hs : 0 < s)
    (w d : α → α → ℝ) (hd : ∀ i, d i i = 0) (K : ℝ) :
    (∃ u, Ultrametric u ∧ InRange 0 B u ∧ cost w d u ≤ K) ↔
      ∃ v, Ultrametric v ∧ InRange c (c+s*B) v ∧
        cost w (affine c s d) v ≤ s^2*K := by
  constructor
  · rintro ⟨u, hu, hb, hk⟩
    obtain ⟨hv, hvb⟩ := affine_ultrametric hc hs hu hb
    refine ⟨affine c s u, hv, hvb, ?_⟩
    rw [cost_affine c s w d u hd hu.diagonal]
    exact mul_le_mul_of_nonneg_left hk (sq_nonneg s)
  · rintro ⟨v, hv, hb, hk⟩
    obtain ⟨hu, hub, heq⟩ := recover_correct hs hv hb
    refine ⟨recover c s v, hu, hub, ?_⟩
    have hcost := cost_affine c s w d (recover c s v) hd hu.diagonal
    rw [heq] at hcost
    rw [hcost] at hk
    exact le_of_mul_le_mul_left hk (sq_pos_of_pos hs)

/-- Paper Theorem 9: one added taxon and a fixed unique input-star MST suffice. -/
theorem normalized_decision_iff [Fintype α] [DecidableEq α]
    {B : ℝ} (hB : 0 < B) {w d : α → α → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hd : Dissimilarity d)
    (hb : InRange 0 B d) (K : ℝ) :
    (∃ u, Ultrametric u ∧ cost w d u ≤ K) ↔
      ∃ t, StarFeasible 3 t ∧
        cost (extendedWeights w) (extend 3 (affine 4 (1/B) d)) t ≤ (1/B)^2*K := by
  have hs : 0 < (1:ℝ)/B := one_div_pos.mpr hB
  have hsb : (1:ℝ)/B * B = 1 := by field_simp [ne_of_gt hB]
  have htop : 4 + (1:ℝ)/B * B = 5 := by rw [hsb]; norm_num
  obtain ⟨hdn, hbn⟩ := affine_data (by norm_num : (0:ℝ) ≤ 4) (le_of_lt hs) hd hb
  have hclip := clip_decision_iff (le_refl (0:ℝ)) (le_of_lt hB) hw hd hb K
  have haff := affine_decision_iff (B := B) (by norm_num : (0:ℝ) ≤ 4) hs w d hd.diagonal K
  have hstar := bounded_star_decision_iff (by norm_num : (0:ℝ) ≤ 3)
    (by norm_num : (3:ℝ) ≤ 4)
    (by rw [htop]; norm_num : (4:ℝ) ≤ 4+(1:ℝ)/B*B)
    (by rw [htop]; norm_num : 4+(1:ℝ)/B*B ≤ 2*(3:ℝ))
    hw hdn hbn ((1/B)^2*K)
  exact hclip.trans (haff.trans hstar)

/-- Paper Theorem 10: the input's off-spoke distances lie strictly above its spokes. -/
theorem normalized_input_bounds [DecidableEq α] {B : ℝ} (hB : 0 < B)
    {d : α → α → ℝ} (hd : Dissimilarity d) (hb : InRange 0 B d) :
    InRange 4 5 (affine 4 (1/B) d) ∧
      (∀ i j, i ≠ j → 3 < affine 4 (1/B) d i j) := by
  have hs : 0 < (1:ℝ)/B := one_div_pos.mpr hB
  have hsb : (1:ℝ)/B * B = 1 := by field_simp [ne_of_gt hB]
  have htop : 4 + (1:ℝ)/B * B = 5 := by rw [hsb]; norm_num
  obtain ⟨_, hbn⟩ := affine_data (by norm_num : (0:ℝ) ≤ 4) (le_of_lt hs) hd hb
  have hb5 : InRange 4 5 (affine 4 (1/B) d) := by
    simpa only [htop] using hbn
  refine ⟨hb5, ?_⟩
  intro i j hij
  have := (hb5 i j hij).1
  linarith

/-- Paper Theorem 11: every triangle of distinct transformed input taxa is strict. -/
theorem normalized_strict_triangle [DecidableEq α] {B : ℝ} (hB : 0 < B)
    {d : α → α → ℝ} (hd : Dissimilarity d) (hb : InRange 0 B d)
    (a b c : Option α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    extend 3 (affine 4 (1/B) d) a b <
      extend 3 (affine 4 (1/B) d) a c + extend 3 (affine 4 (1/B) d) c b := by
  have hn := (normalized_input_bounds hB hd hb).1
  cases a <;> cases b <;> cases c
  · exact (hab rfl).elim
  · exact (hab rfl).elim
  · exact (hac rfl).elim
  · rename_i b c
    have hcb : c ≠ b := by intro h; subst c; exact hbc rfl
    have h := (hn c b hcb).1
    simp only [extend]
    linarith
  · exact (hbc rfl).elim
  · rename_i a c
    have hac' : a ≠ c := by intro h; subst c; exact hac rfl
    have h := (hn a c hac').1
    simp only [extend]
    linarith
  · rename_i a b
    have hab' : a ≠ b := by intro h; subst b; exact hab rfl
    have h := (hn a b hab').2
    simp only [extend]
    linarith
  · rename_i a b c
    have hab' : a ≠ b := by intro h; subst b; exact hab rfl
    have hac' : a ≠ c := by intro h; subst c; exact hac rfl
    have hcb' : c ≠ b := by intro h; subst c; exact hbc rfl
    have h₁ := (hn a b hab').2
    have h₂ := (hn a c hac').1
    have h₃ := (hn c b hcb').1
    simp only [extend]
    linarith

/-- Paper Theorem 12: the explicit inverse loses no objective quality. -/
theorem normalized_recovery [Fintype α] [DecidableEq α]
    {B : ℝ} (hB : 0 < B) {w d : α → α → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hd : Dissimilarity d) (hb : InRange 0 B d)
    {t : Option α → Option α → ℝ} (ht : StarFeasible 3 t) :
    let u := recover 4 (1/B) (clipped 4 5 (restrict t))
    Ultrametric u ∧ InRange 0 B u ∧
      cost w d u ≤ B^2 * cost (extendedWeights w) (extend 3 (affine 4 (1/B) d)) t := by
  dsimp
  have hs : 0 < (1:ℝ)/B := one_div_pos.mpr hB
  have hsb : (1:ℝ)/B * B = 1 := by field_simp [ne_of_gt hB]
  have htop : 4 + (1:ℝ)/B * B = 5 := by rw [hsb]; norm_num
  obtain ⟨hdn, _⟩ := affine_data (by norm_num : (0:ℝ) ≤ 4) (le_of_lt hs) hd hb
  have hbn := (normalized_input_bounds hB hd hb).1
  obtain ⟨hut, _, het⟩ := (star_feasible_iff (by norm_num : (0:ℝ) ≤ 3) t).1 ht
  obtain ⟨huc, hbc, hcc⟩ := clip_correct (by norm_num : (0:ℝ) ≤ 4)
    (by norm_num : (4:ℝ) ≤ 5) hw hdn hbn hut
  have hbc' : InRange 4 (4+(1:ℝ)/B*B) (clipped 4 5 (restrict t)) := by
    simpa only [htop] using hbc
  obtain ⟨hur, hbr, her⟩ := recover_correct hs huc hbc'
  refine ⟨hur, hbr, ?_⟩
  have hscale := cost_affine 4 (1/B) w d
    (recover 4 (1/B) (clipped 4 5 (restrict t))) hd.diagonal hur.diagonal
  rw [her] at hscale
  have hcost : (1/B)^2 * cost w d (recover 4 (1/B) (clipped 4 5 (restrict t))) ≤
      cost (extendedWeights w) (extend 3 (affine 4 (1/B) d)) t := by
    rw [← hscale, het, cost_extend]
    exact hcc
  have hcancel : B^2 * ((1:ℝ)/B)^2 = 1 := by field_simp [ne_of_gt hB]
  calc
    _ = B^2 * ((1/B)^2 * cost w d
        (recover 4 (1/B) (clipped 4 5 (restrict t)))) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcost (sq_nonneg B)

end StarMST
