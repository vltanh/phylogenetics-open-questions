module

public import IndependentSwitching.ResolutionDefs

@[expose] public section
namespace IndependentSwitching

section

open Finset

universe u

private def band (k : PairKind) (x : ℝ) : Prop :=
  match k with
  | .ordinary => x = 1 / 4
  | .hybrid => 1 / 16 < x ∧ x < 1 / 8
  | .other => 0 < x ∧ (x ≤ 1 / 16 ∨ x = 1 / 8)

private theorem band_bounds {k : PairKind} {x : ℝ} (h : band k x) :
    0 < x ∧ x ≤ 1 / 4 ∧ (k ≠ .ordinary → x ≤ 1 / 8) := by
  cases k <;> simp [band] at h ⊢
  · rw [h]
    norm_num
  · constructor <;> [linarith; constructor <;> linarith]
  · rcases h with ⟨_,h|h⟩
    all_goals constructor <;> [linarith; constructor <;> linarith]

private theorem band_unique {k l : PairKind} {x : ℝ} (h : band k x) (g : band l x) :
    k = l := by
  cases k <;> cases l <;> try rfl
  all_goals simp only [band] at h g
  all_goals first | linarith | rcases h with ⟨_, _|_⟩ <;> linarith | rcases g with ⟨_, _|_⟩ <;> linarith

private theorem extend_one {k : PairKind} {x : ℝ} (h : band k x) :
    band .other (1 / 2 * x) := by
  obtain ⟨hp, _, hn⟩ := band_bounds h
  refine ⟨by linarith, ?_⟩
  by_cases hk : k = .ordinary
  · subst k
    right
    simp only [band] at h
    linarith
  · left
    linarith [hn hk]

private theorem extend_side {k l : PairKind} {x y : ℝ} (h : band k x) (g : band l y) :
    band (if k = .ordinary then .hybrid else .other)
      ((((1 : ℝ) / 2) ^ 2 * y + 1 / 2 * x) / 2) := by
  obtain ⟨hp, _, hn⟩ := band_bounds h
  obtain ⟨_, _, _⟩ := band_bounds g
  by_cases hk : k = .ordinary
  · subst k
    simp only [band, ite_true] at h ⊢
    constructor <;> linarith
  · simp only [hk, ite_false, band]
    refine ⟨by linarith, Or.inl ?_⟩
    linarith [hn hk]

variable {X : Type u} [DecidableEq X]

private theorem signal_band (w : List (Peel X)) (x y : X) :
    band (pairKind w x y) (pairSignal (1 / 2) w x y) := by
  induction w generalizing x y with
  | nil => norm_num [pairKind, pairSignal, band]
  | cons t w ih =>
    rw [pairKind, pairSignal]
    by_cases hm : x = t.a ∧ y = t.b ∨ x = t.b ∧ y = t.a
    · obtain ⟨_, _, _⟩ := band_bounds (ih x y)
      cases ht : t.hybrid <;> simp only [hm, ite_true, Bool.false_eq_true, ite_false, band]
      · norm_num
      · constructor <;> linarith
    simp only [hm, ite_false]
    by_cases hx : x = t.b
    · cases ht : t.hybrid <;> simp only [hx, true_or, ite_true, Bool.false_eq_true,
        false_and, true_and, ite_false]
      · exact extend_one (ih t.a y)
      · exact extend_side (ih t.b y) (ih t.a y)
    by_cases hy : y = t.b
    · cases ht : t.hybrid <;> simp only [hx, hy, false_or, ite_true, Bool.false_eq_true,
        false_and, true_and, ite_false]
      · exact extend_one (ih x t.a)
      · exact extend_side (ih x t.b) (ih x t.a)
    simp only [hx, hy, false_or, ite_false]
    split
    · exact extend_one (ih x y)
    · exact ih x y

theorem pair_kind_test (w : List (Peel X)) (x y : X) :
    (pairKind w x y = .ordinary ↔ pairSignal (1 / 2) w x y = 1 / 4) ∧
    (pairKind w x y = .hybrid ↔
      1 / 16 < pairSignal (1 / 2) w x y ∧ pairSignal (1 / 2) w x y < 1 / 8) := by
  have h := signal_band w x y
  constructor
  · exact ⟨fun hk => by rw [hk] at h; exact h, fun he => band_unique h he⟩
  · exact ⟨fun hk => by rw [hk] at h; exact h, fun he => band_unique h he⟩

theorem pair_signal_pos (w : List (Peel X)) (x y : X) (z : ℝ) (hz : 0 < z) :
    0 < pairSignal z w x y := by
  induction w generalizing x y with
  | nil =>
    rw [pairSignal]
    positivity
  | cons t w ih =>
    have h := ih x y
    have h₁ := ih t.a y
    have h₂ := ih x t.a
    rw [pairSignal]
    split_ifs <;> positivity

theorem hybrid_orientation (t : Peel X) (w : List (Peel X)) (c : X)
    (hab : t.a ≠ t.b) (ha : c ≠ t.a) (hb : c ≠ t.b) (ht : t.hybrid = true) :
    pairSignal 2 (t :: w) t.a c < pairSignal 2 (t :: w) t.b c := by
  simp [pairSignal, hab, ha, hb, ht]
  linarith [pair_signal_pos w t.b c 2 (by norm_num)]

private theorem equal_ready {w v : List (Peel X)} {S : Set X}
    (h : sameSignals S (1 / 2) w v) :
    peelablePairs S w = peelablePairs S v := by
  ext xy
  simp only [peelablePairs, Set.mem_ofPred_eq]
  by_cases hxy : xy.1 ∈ S ∧ xy.2 ∈ S ∧ xy.1 ≠ xy.2
  · have hk := signal_band w xy.1 xy.2
    rw [h xy.1 hxy.1 xy.2 hxy.2.1 hxy.2.2] at hk
    rw [band_unique hk (signal_band v xy.1 xy.2)]
  · tauto

private theorem equal_heads {t s : Peel X} {w v : List (Peel X)}
    {S : Set X} {pick : Set (X × X) → X × X}
    (hw : orderedHistory pick S (t :: w)) (hv : orderedHistory pick S (s :: v))
    (hh : sameSignals S (1 / 2) (t :: w) (s :: v))
    (hd : sameSignals S 2 (t :: w) (s :: v)) : t = s := by
  rw [orderedHistory] at hw hv
  obtain ⟨ha, hb, hab, marker, sel, _⟩ := hw
  obtain ⟨_, _, hcd, _, alt, _⟩ := hv
  rw [equal_ready hh] at sel
  have key :
      (t.a = s.a ∧ t.b = s.b) ∨ (t.a = s.b ∧ t.b = s.a) := by
    rcases sel with h|⟨_,h⟩ <;> rcases alt with k|⟨_,k⟩ <;>
      rw [h] at k <;> simp only [Prod.mk.injEq] at k <;> tauto
  have he := hh t.a ha t.b hb hab
  have h : t.hybrid = s.hybrid := by
    have hh₁ := signal_band (t :: w) t.a t.b
    rw [he] at hh₁
    have hpair := band_unique hh₁ (signal_band (s :: v) t.a t.b)
    simp only [pairKind, key, and_self, true_or, ite_true] at hpair
    cases ht : t.hybrid <;> cases hs : s.hybrid <;> simp_all only [ite_true,
      Bool.false_eq_true, ite_false, reduceCtorEq]
  rcases key with same|⟨h₁,h₂⟩
  · cases t
    cases s
    simp only [Peel.mk.injEq] at *
    exact ⟨same.1, same.2, h⟩
  · have ht : t.hybrid = true := by
      by_contra hn
      simp only [← h, hn, false_and, or_false] at sel alt
      rw [sel, Prod.mk.injEq] at alt
      exact hab (alt.1.trans h₂.symm)
    obtain ⟨c, hc, hca, hcb⟩ := marker ht
    have hs := hybrid_orientation s v c hcd (h₂ ▸ hcb) (h₁ ▸ hca) (h ▸ ht)
    have ht' := hybrid_orientation t w c hab hca hcb ht
    rw [hd t.a ha c hc hca.symm, hd t.b hb c hc hcb.symm, h₁, h₂] at ht'
    exact False.elim ((lt_asymm ht' hs))

private theorem same_tail {t : Peel X} {w v : List (Peel X)} {S : Set X} {z : ℝ}
    (ha : t.a ∈ S) (hab : t.a ≠ t.b) (hz : 0 < z)
    (h : sameSignals S z (t :: w) (t :: v)) :
    sameSignals (if t.hybrid then S else S \ {t.b}) z w v := by
  have outside (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) (hxy : x ≠ y)
      (hxb : x ≠ t.b) (hyb : y ≠ t.b) :
      pairSignal z w x y = pairSignal z v x y := by
    have e := h x hx y hy hxy
    simp only [pairSignal, hxb, hyb, and_false, false_and, false_or, ite_false] at e
    split at e
    · exact mul_left_cancel₀ hz.ne' e
    · exact e
  cases ht : t.hybrid
  · simp only [Bool.false_eq_true, ite_false]
    intro x hx y hy hxy
    exact outside x hx.1 y hy.1 hxy hx.2 hy.2
  simp only [ite_true]
  intro x hx y hy hxy
  have e := h x hx y hy hxy
  rw [pairSignal, pairSignal] at e
  by_cases hm : x = t.a ∧ y = t.b ∨ x = t.b ∧ y = t.a
  · simp only [hm, ht, ite_true] at e
    exact mul_left_cancel₀ (pow_ne_zero 2 hz.ne') (by linarith)
  simp only [hm, ite_false, ht, ite_true] at e
  by_cases hxb : x = t.b
  · have hyb : y ≠ t.b := fun hh => hxy (hxb.trans hh.symm)
    have hay : t.a ≠ y := fun hh => hm (Or.inr ⟨hxb, hh.symm⟩)
    rw [ite_eq_left hxb, ite_eq_left hxb, outside t.a ha y hy hay hab hyb] at e
    exact mul_left_cancel₀ hz.ne' (by linarith)
  by_cases hyb : y = t.b
  · have hxa : x ≠ t.a := fun hh => hm (Or.inl ⟨hh, hyb⟩)
    simp only [hxb, ite_false] at e
    rw [ite_eq_left hyb, ite_eq_left hyb, outside x hx t.a ha hxa hxb hab] at e
    exact mul_left_cancel₀ hz.ne' (by linarith)
  exact outside x hx y hy hxy hxb hyb

private theorem nonempty_pair {t : Peel X} {w : List (Peel X)}
    {S : Set X} {pick : Set (X × X) → X × X}
    (hw : orderedHistory pick S (t :: w)) :
    ¬sameSignals S (1 / 2) (t :: w) [] := by
  intro h
  rw [orderedHistory] at hw
  have hh := signal_band (t :: w) t.a t.b
  rw [h t.a hw.1 t.b hw.2.1 hw.2.2.1] at hh
  cases ht : t.hybrid <;> norm_num [pairSignal, pairKind, ht, band] at hh

/-- `lem:ordered` The generating functions at one half and two determine the reduction history. -/
theorem ordered_history_unique (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (hw : orderedHistory pick S w) (hv : orderedHistory pick S v)
    (hh : sameSignals S (1 / 2) w v) (hd : sameSignals S 2 w v) : w = v := by
  induction w generalizing v S with
  | nil =>
    cases v with
    | nil => rfl
    | cons t v =>
      exact False.elim (nonempty_pair hv (fun x hx y hy hxy => (hh x hx y hy hxy).symm))
  | cons t w ih =>
    cases v with
    | nil => exact False.elim (nonempty_pair hw hh)
    | cons s v =>
      have he := equal_heads hw hv hh hd
      subst s
      rw [orderedHistory] at hw hv
      obtain ⟨ha, _, hab, _, _, hw⟩ := hw
      exact congrArg (List.cons t) (ih _ v hw hv.2.2.2.2.2
        (same_tail ha hab (by norm_num) hh) (same_tail ha hab (by norm_num) hd))

end

end IndependentSwitching
