module

public import RFSpr.Defs

@[expose] public section

open scoped BigOperators
open Finset RFSpr

noncomputable section

namespace RFSprChallenge

theorem half_rf_shared_count {σ : Type} [DecidableEq σ] (A B : Finset σ)
    (heq : A.card = B.card) :
    halfRF A B = A.card - (A ∩ B).card := by
  have ha := card_sdiff_add_card_inter A B
  have hb := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hb
  unfold halfRF
  omega

theorem rf_guide_replacement {σ : Type} [DecidableEq σ]
    (A R : Finset σ) (old new : σ) (rank : ℕ)
    (hold : old ∈ A) (hnew : new ∉ A) :
    guideDistance (insert new (A.erase old)) R rank - guideDistance A R rank =
      (if old ∈ R then (1 : ℤ) else 0) - (if new ∈ R then (1 : ℤ) else 0) := by
  have hnew' : new ∉ (A ∩ R).erase old := fun h =>
    hnew (mem_inter.mp (mem_erase.mp h).2).1
  unfold guideDistance
  rw [inter_insert, erase_inter]
  by_cases ho : old ∈ R
  · have hom : old ∈ A ∩ R := mem_inter.mpr ⟨hold, ho⟩
    have hpos : 1 ≤ (A ∩ R).card := card_pos.mpr ⟨old, hom⟩
    by_cases hn : new ∈ R <;>
      simp [ho, hn, hnew', card_erase_of_mem hom, Nat.cast_sub hpos]
  · have hom : old ∉ A ∩ R := fun h => ho (mem_inter.mp h).2
    have hnmem : new ∉ A ∩ R := fun h => hnew (mem_inter.mp h).1
    by_cases hn : new ∈ R <;> simp [ho, hn, hom, hnmem]

theorem attachment_radius_count {σ : Type} [DecidableEq σ]
    (shared old new : Finset σ) (r : ℕ)
    (hOld : Disjoint shared old) (hNew : Disjoint shared new)
    (hDiff : Disjoint old new) (heq : old.card = r ∧ new.card = r) :
    halfRF (shared ∪ old) (shared ∪ new) = r := by
  have lost : ∀ x, x ∈ (shared ∪ old) \ (shared ∪ new) ↔ x ∈ old := by
    intro x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hx | hx, hy⟩
      · exact (hy (Or.inl hx)).elim
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, fun hy => hy.elim
        (fun hs => (disjoint_left.mp hOld hs hx).elim)
        (fun hn => (disjoint_left.mp hDiff hx hn).elim)⟩
  have added : ∀ x, x ∈ (shared ∪ new) \ (shared ∪ old) ↔ x ∈ new := by
    intro x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hx | hx, hy⟩
      · exact (hy (Or.inl hx)).elim
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, fun hy => hy.elim
        (fun hs => (disjoint_left.mp hNew hs hx).elim)
        (fun ho => (disjoint_left.mp hDiff ho hx).elim)⟩
  unfold halfRF
  rw [Finset.ext lost, Finset.ext added, heq.1, heq.2]
  omega

private theorem minCost_le_of {α : Type} (p : α → Prop) (cost : α → ℕ)
    {a : α} (ha : p a) : minCost p cost ≤ cost a :=
  Nat.sInf_le ⟨a, ha, rfl⟩

private theorem minCost_attained {α : Type} (p : α → Prop) (cost : α → ℕ)
    (h : ∃ a, p a) : ∃ a, p a ∧ cost a = minCost p cost := by
  obtain ⟨a, ha⟩ := h
  apply Nat.sInf_mem (s := {n | ∃ a, p a ∧ cost a = n})
  exact ⟨cost a, a, ha, rfl⟩

theorem unit_change_message {S : Type} [DecidableEq S] (f : S → ℕ) (s : S) :
    minCost (fun _ : S => True) (fun t => f t + if s = t then 0 else 1) =
      min (f s) (1 + minCost (fun _ : S => True) f) := by
  obtain ⟨t, _, ht⟩ := minCost_attained (fun _ : S => True) f ⟨s, trivial⟩
  apply le_antisymm
  · apply le_min
    · simpa using minCost_le_of (fun _ : S => True)
        (fun t => f t + if s = t then 0 else 1) (a := s) trivial
    · have h := minCost_le_of (fun _ : S => True)
        (fun t => f t + if s = t then 0 else 1) (a := t) trivial
      by_cases heq : s = t
      · rw [ite_eq_left heq] at h
        omega
      · rw [ite_eq_right heq] at h
        omega
  · obtain ⟨u, _, hu⟩ := minCost_attained (fun _ : S => True)
      (fun t => f t + if s = t then 0 else 1) ⟨s, trivial⟩
    by_cases heq : s = u
    · subst u
      simp [← hu]
    · have hle := minCost_le_of (fun _ : S => True) f (a := u) trivial
      rw [← hu]
      simp only [ite_eq_right heq]
      exact (min_le_right _ _).trans (by omega)

theorem attachment_minimum {S A B C : Type}
    (pA : S → A → Prop) (pB : S → B → Prop) (pC : S → C → Prop)
    (fA : S → A → ℕ) (fB : S → B → ℕ) (fC : S → C → ℕ)
    (hA : ∀ s, ∃ a, pA s a) (hB : ∀ s, ∃ b, pB s b)
    (hC : ∀ s, ∃ c, pC s c) :
    minCost (fun x : S × A × B × C => pA x.1 x.2.1 ∧ pB x.1 x.2.2.1 ∧ pC x.1 x.2.2.2)
      (fun x => fA x.1 x.2.1 + fB x.1 x.2.2.1 + fC x.1 x.2.2.2) =
      minCost (fun _ : S => True) (fun s =>
        minCost (pA s) (fA s) + minCost (pB s) (fB s) + minCost (pC s) (fC s)) := by
  classical
  cases isEmpty_or_nonempty S with
  | inl h =>
      let : IsEmpty S := h
      have hProd : IsEmpty (S × A × B × C) :=
        ⟨fun x => isEmptyElim x.1⟩
      let := hProd
      simp [minCost]
  | inr h =>
      let minimum (s : S) := minCost (pA s) (fA s) +
        minCost (pB s) (fB s) + minCost (pC s) (fC s)
      let eligible (x : S × A × B × C) :=
        pA x.1 x.2.1 ∧ pB x.1 x.2.2.1 ∧ pC x.1 x.2.2.2
      let subtotal (x : S × A × B × C) :=
        fA x.1 x.2.1 + fB x.1 x.2.2.1 + fC x.1 x.2.2.2
      change minCost eligible subtotal = minCost (fun _ : S => True) minimum
      obtain ⟨s, _, hs⟩ := minCost_attained (fun _ : S => True) minimum
        ⟨Classical.choice h, trivial⟩
      obtain ⟨a, ha, ea⟩ := minCost_attained (pA s) (fA s) (hA s)
      obtain ⟨b, hb, eb⟩ := minCost_attained (pB s) (fB s) (hB s)
      obtain ⟨c, hc, ec⟩ := minCost_attained (pC s) (fC s) (hC s)
      have hEligible : eligible (s, a, b, c) := ⟨ha, hb, hc⟩
      apply le_antisymm
      · have hle := minCost_le_of eligible subtotal hEligible
        simpa only [subtotal, ea, eb, ec, show
          minCost (pA s) (fA s) + minCost (pB s) (fB s) + minCost (pC s) (fC s) =
            minimum s from rfl, hs] using hle
      · obtain ⟨⟨s', a', b', c'⟩, ⟨ha', hb', hc'⟩, hsum⟩ :=
          minCost_attained eligible subtotal ⟨(s, a, b, c), hEligible⟩
        have hle := minCost_le_of (fun _ : S => True) minimum (a := s') trivial
        have hla := minCost_le_of (pA s') (fA s') ha'
        have hlb := minCost_le_of (pB s') (fB s') hb'
        have hlc := minCost_le_of (pC s') (fC s') hc'
        dsimp [minimum, subtotal] at *
        omega

theorem nearest_improving_shell {T : Type} (C : Finset T)
    (score radius : T → ℕ) (start : T) :
    (∀ x ∈ C, score start ≤ score x) ∨
    (∃ winner ∈ C, score winner < score start ∧
      ∀ x ∈ C, score x < score start → radius winner ≤ radius x ∧
        (radius winner = radius x → score winner ≤ score x)) := by
  classical
  let improving := C.filter fun x => score x < score start
  by_cases hC : improving.Nonempty
  · right
    obtain ⟨nearest, hnearest, hmin⟩ := exists_min_image improving radius hC
    let shell := improving.filter fun x => radius x = radius nearest
    have hs : shell.Nonempty := ⟨nearest, mem_filter.mpr ⟨hnearest, rfl⟩⟩
    obtain ⟨winner, hwinner, hscore⟩ := exists_min_image shell score hs
    obtain ⟨hw, hr⟩ := mem_filter.mp hwinner
    obtain ⟨hmem, himproves⟩ := mem_filter.mp hw
    refine ⟨winner, hmem, himproves, ?_⟩
    intro x hx hbetter
    have hxi : x ∈ improving := mem_filter.mpr ⟨hx, hbetter⟩
    exact ⟨hr ▸ hmin x hxi, fun heq =>
      hscore x (mem_filter.mpr ⟨hxi, heq.symm.trans hr⟩)⟩
  · left
    intro x hx
    by_contra! hb
    exact hC ⟨x, mem_filter.mpr ⟨hx, hb⟩⟩

theorem classified_trap_shells {T : Type} (start target : T)
    (score radius : T → ℕ) (onBackbone : T → Prop) (K n : ℕ) (hn : 5 ≤ n)
    (hrZero : ∀ t, radius t = 0 ↔ t = start)
    (hrTarget : radius target = n - 3)
    (hStart : score start = K + 5) (hTarget : score target = K + 4)
    (hOtherAttachment : ∀ t, onBackbone t → t ≠ start → t ≠ target → score t = K + 6)
    (hOtherBackbone : ∀ t, ¬ onBackbone t → K + 7 ≤ score t)
    (hIntermediate : ∀ r, 0 < r → r < n - 3 → ∃ t, onBackbone t ∧ radius t = r) :
    (∀ t, score t < score start ↔ t = target) ∧
    (∀ r ≤ n - 3,
      (∃ t, radius t = r ∧ score t = shellMinimum K n r) ∧
      (∀ t, radius t = r → shellMinimum K n r ≤ score t)) := by
  classical
  have hstartRadius := (hrZero start).2 rfl
  have hdistinct : target ≠ start := by
    intro heq
    rw [heq, hstartRadius] at hrTarget
    omega
  have hOther : ∀ t, t ≠ start → t ≠ target → K + 6 ≤ score t := by
    intro t hs ht
    by_cases hb : onBackbone t
    · rw [hOtherAttachment t hb hs ht]
    · have := hOtherBackbone t hb
      omega
  refine ⟨?_, ?_⟩
  · intro t
    by_cases ht : t = target
    · subst t
      simp [hTarget, hStart]
    · by_cases hs : t = start
      · subst t
        simp [ht]
      · have := hOther t hs ht
        simp only [ht, iff_false]
        omega
  · intro r hr
    by_cases hzero : r = 0
    · subst r
      refine ⟨⟨start, hstartRadius, by simp [shellMinimum, hStart]⟩, ?_⟩
      intro t ht
      rw [(hrZero t).1 ht]
      simp [shellMinimum, hStart]
    · by_cases hlast : r = n - 3
      · subst r
        refine ⟨⟨target, hrTarget, by simp [shellMinimum, hTarget, hzero]⟩, ?_⟩
        intro t ht
        by_cases heq : t = target
        · subst t
          simp [shellMinimum, hTarget, hzero]
        · have hnot : t ≠ start := by
            intro hs
            exact hzero (ht.symm.trans (hs ▸ hstartRadius))
          have := hOther t hnot heq
          simp [shellMinimum, hzero]
          omega
      · have different (t : T) (ht : radius t = r) : t ≠ start ∧ t ≠ target :=
          ⟨fun hs => hzero (ht.symm.trans (hs ▸ hstartRadius)),
            fun heq => hlast (ht.symm.trans (heq ▸ hrTarget))⟩
        obtain ⟨t, hb, ht⟩ := hIntermediate r (by omega) (by omega)
        obtain ⟨hs, htarget⟩ := different t ht
        refine ⟨⟨t, ht, by simp [shellMinimum, hzero, hlast, hOtherAttachment t hb hs htarget]⟩, ?_⟩
        intro u hu
        have hdiff := different u hu
        simpa [shellMinimum, hzero, hlast] using hOther u hdiff.1 hdiff.2

theorem trap_penalty_threshold {T : Type} (score radius : T → ℕ)
    (start target : T) (r : ℕ) (hr : 0 < r)
    (hrStart : radius start = 0) (hrTarget : radius target = r)
    (hgap : score target+1 = score start)
    (hother : ∀ x, x ≠ start → x ≠ target → score start < score x)
    (penalty : ℝ) (hpenalty : 0 ≤ penalty) :
    let penalized := fun x => (score x : ℝ) + penalty*(radius x : ℝ)
    (penalty < 1/(r : ℝ) → ∀ x, x ≠ target → penalized target < penalized x) ∧
    (penalty = 1/(r : ℝ) → penalized target = penalized start ∧
      ∀ x, x ≠ start → x ≠ target → penalized start < penalized x) ∧
    (1/(r : ℝ) < penalty → ∀ x, x ≠ start → penalized start < penalized x) := by
  dsimp
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hgap' : (score target : ℝ) + 1 = (score start : ℝ) := by exact_mod_cast hgap
  have hother' : ∀ x, x ≠ start → x ≠ target →
      (score start : ℝ) < (score x : ℝ) + penalty * (radius x : ℝ) := by
    intro x hs ht
    have hlt : (score start : ℝ) < (score x : ℝ) := by exact_mod_cast hother x hs ht
    exact hlt.trans_le (le_add_of_nonneg_right (mul_nonneg hpenalty (Nat.cast_nonneg _)))
  simp only [hrStart, hrTarget, Nat.cast_zero, mul_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro h x hx
    have hlt := (lt_div_iff₀ hr').mp h
    have ht : (score target : ℝ) + penalty * (r : ℝ) < (score start : ℝ) := by
      linarith
    by_cases hs : x = start
    · simpa [hs, hrStart] using ht
    · exact ht.trans (hother' x hs hx)
  · intro h
    have ht := (eq_div_iff hr'.ne').mp h
    exact ⟨by linarith, hother'⟩
  · intro h x hx
    by_cases ht : x = target
    · have hlt := (div_lt_iff₀ hr').mp h
      rw [ht, hrTarget]
      linarith
    · exact hother' x hx ht

end RFSprChallenge
