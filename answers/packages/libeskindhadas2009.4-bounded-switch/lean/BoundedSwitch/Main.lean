module

public import BoundedSwitch.Defs

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace BoundedSwitch

theorem fill_interval {X : Type} [Fintype X] (before : X → X → Prop)
    (trans : ∀ x y z, before x y → before y z → before x z)
    (acyclic : ∀ x, ¬ before x x)
    (lo hi : ℝ) (interval : lo < hi) (pins : X → Option ℝ)
    (inside : ∀ x a, pins x = some a → lo < a ∧ a < hi)
    (ordered : ∀ x y a b, before x y → pins x = some a → pins y = some b → a < b) :
    ∃ times : X → ℝ, (∀ x, lo < times x ∧ times x < hi) ∧
      (∀ x a, pins x = some a → times x = a) ∧
      ∀ x y, before x y → times x < times y := by
  classical
  let remaining (labels : X → Option ℝ) := (Finset.univ.filter fun x => labels x = none).card
  suffices finish : ∀ n (labels : X → Option ℝ), remaining labels = n →
      (∀ x a, labels x = some a → lo < a ∧ a < hi) →
      (∀ x y a b, before x y → labels x = some a → labels y = some b → a < b) →
      ∃ times : X → ℝ, (∀ x, lo < times x ∧ times x < hi) ∧
        (∀ x a, labels x = some a → times x = a) ∧
        ∀ x y, before x y → times x < times y from finish _ pins rfl inside ordered
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro labels hcount inLabels labelOrder
    by_cases all : ∀ x, labels x ≠ none
    · let times (x : X) := (labels x).getD lo
      have selected (x : X) : labels x = some (times x) := by
        cases hx : labels x with
        | none => exact (all x hx).elim
        | some a => simp [times, hx]
      refine ⟨times, fun x => inLabels x _ (selected x), ?_, ?_⟩
      · intro x a ha
        exact Option.some.inj ((selected x).symm.trans ha)
      · intro x y hxy
        exact labelOrder x y _ _ hxy (selected x) (selected y)
    · push Not at all
      obtain ⟨x, hx⟩ := all
      let left := insert lo ((Finset.univ.filter fun y => before y x).image (fun y => (labels y).getD lo))
      let right := insert hi ((Finset.univ.filter fun y => before x y).image (fun y => (labels y).getD hi))
      have hl : left.Nonempty := ⟨lo, Finset.mem_insert_self _ _⟩
      have hu : right.Nonempty := ⟨hi, Finset.mem_insert_self _ _⟩
      have leftCase {a : ℝ} (ha : a ∈ left) : a = lo ∨ ∃ y, before y x ∧ labels y = some a := by
        rcases Finset.mem_insert.mp ha with e | hmem
        · exact Or.inl e
        rcases Finset.mem_image.mp hmem with ⟨y, hy, rfl⟩
        cases hly : labels y with
        | none => exact Or.inl (by simp)
        | some v => exact Or.inr ⟨y, (Finset.mem_filter.mp hy).2, by simp [hly]⟩
      have rightCase {a : ℝ} (ha : a ∈ right) : a = hi ∨ ∃ y, before x y ∧ labels y = some a := by
        rcases Finset.mem_insert.mp ha with e | hmem
        · exact Or.inl e
        rcases Finset.mem_image.mp hmem with ⟨y, hy, rfl⟩
        cases hly : labels y with
        | none => exact Or.inl (by simp)
        | some v => exact Or.inr ⟨y, (Finset.mem_filter.mp hy).2, by simp [hly]⟩
      have separated : left.max' hl < right.min' hu := by
        rcases leftCase (left.max'_mem hl) with hlo | ⟨y, hy, hly⟩ <;>
          rcases rightCase (right.min'_mem hu) with hhi | ⟨z, hz, hlz⟩
        · simpa [hlo, hhi] using interval
        · simpa [hlo] using (inLabels z _ hlz).1
        · simpa [hhi] using (inLabels y _ hly).2
        · exact labelOrder y z _ _ (trans y x z hy hz) hly hlz
      obtain ⟨value, hleft, hright⟩ := exists_between separated
      let next := Function.update labels x (some value)
      have left_lt {a : ℝ} (ha : a ∈ left) : a < value :=
        (Finset.le_max' _ _ ha).trans_lt hleft
      have lt_right {a : ℝ} (ha : a ∈ right) : value < a :=
        hright.trans_le (Finset.min'_le _ _ ha)
      have nextInside (y : X) (a : ℝ) (hy : next y = some a) : lo < a ∧ a < hi := by
        by_cases e : y = x
        · subst y
          have : value = a := by simpa [next] using hy
          subst a
          exact ⟨left_lt (Finset.mem_insert_self _ _), lt_right (Finset.mem_insert_self _ _)⟩
        · exact inLabels y a (by simpa [next, Function.update_of_ne e] using hy)
      have nextOrder (y z : X) (a b : ℝ) (hyz : before y z)
          (hy : next y = some a) (hz : next z = some b) : a < b := by
        by_cases ey : y = x
        · subst y
          have ez : z ≠ x := fun e => acyclic x (e ▸ hyz)
          have hb : labels z = some b := by simpa [next, Function.update_of_ne ez] using hz
          have ha : value = a := by simpa [next] using hy
          subst a
          apply lt_right
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz⟩, by simp [hb]⟩)
        · have ha : labels y = some a := by simpa [next, Function.update_of_ne ey] using hy
          by_cases ez : z = x
          · subst z
            have hb : value = b := by simpa [next] using hz
            subst b
            apply left_lt
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz⟩, by simp [ha]⟩)
          · exact labelOrder y z a b hyz ha (by simpa [next, Function.update_of_ne ez] using hz)
      have decrease : remaining next < n := by
        rw [← hcount]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro y hy
          have hny := (Finset.mem_filter.mp hy).2
          by_cases e : y = x
          · simp [next, e] at hny
          · simp [next, Function.update_of_ne e] at hny
            simp [hny]
        · intro e
          have hmem : x ∈ Finset.univ.filter (fun y => labels y = none) := by simp [hx]
          rw [← e] at hmem
          simp [next] at hmem
      obtain ⟨times, htimes, agrees, progresses⟩ :=
        ih (remaining next) decrease next rfl nextInside nextOrder
      refine ⟨times, htimes, ?_, progresses⟩
      intro y a ha
      have hne : y ≠ x := by
        intro h
        subst y
        simp [hx] at ha
      exact agrees y a (by simpa [next, Function.update_of_ne hne] using ha)

theorem reduce_timing {H P : Type} (hostArc : H → H → Prop) (parasiteArc : P → P → Prop)
    (sig : Signature H P) (image : P → Placement H)
    (placementsValid : LocalChronology hostArc parasiteArc sig image)
    (host : H → ℝ) (parasite : P → ℝ)
    (full : FullTiming hostArc parasiteArc sig image host parasite) :
    ReducedTiming hostArc parasiteArc sig host parasite := by
  refine ⟨full.1, ?_, ?_⟩
  · intro p q s hpq hs
    have localRule := placementsValid.2 p q hpq
    rw [hs] at localRule
    refine ⟨?_, full.2.2.2 p q s hpq hs⟩
    simpa [localRule.2.1, localRule.2.2.1] using full.2.2.1 p
  · intro p q _ _ path
    have monotone (a b : P) (walk : Relation.TransGen parasiteArc a b) : parasite a < parasite b := by
      induction walk with
      | single h => exact full.2.1 _ _ h
      | tail _ h ih => exact ih.trans (full.2.1 _ _ h)
    exact monotone p q path

theorem complete_signature {H P : Type} [Fintype H] [Fintype P]
    (hostArc : H → H → Prop) (parasiteArc : P → P → Prop)
    (acyclic : ∀ p, ¬ Relation.TransGen parasiteArc p p)
    (sig : Signature H P) (image : P → Placement H)
    (placementsValid : LocalChronology hostArc parasiteArc sig image)
    (host : H → ℝ) (switch : P → ℝ)
    (possible : ReducedTiming hostArc parasiteArc sig host switch) :
    ∃ parasite : P → ℝ, FullTiming hostArc parasiteArc sig image host parasite ∧
      ∀ p, Switching parasiteArc sig p → parasite p = switch p := by
  classical
  let insideEdge (e : H × H) (p : P) := (image p).edge = e ∧ (image p).atEndpoint = false
  let arrives (e : H × H) (p q : P) :=
    ∃ s, sig p q = some s ∧ s.receiver = e ∧ s.atEndpoint = false
  let precedes (e : H × H) (p q : P) :=
    parasiteArc p q ∧ insideEdge e q ∧
      ((sig p q = none ∧ insideEdge e p) ∨ arrives e p q)
  let fixed (e : H × H) (p : P) :=
    (insideEdge e p ∧ Switching parasiteArc sig p) ∨
      (∃ q, parasiteArc p q ∧ insideEdge e q ∧ arrives e p q)
  let pins (e : H × H) (p : P) := if fixed e p then some (switch p) else none
  have ancestry (e : H × H) {p q : P} (walk : Relation.TransGen (precedes e) p q) :
      Relation.TransGen parasiteArc p q := by
    induction walk with
    | single h => exact Relation.TransGen.single h.1
    | tail _ h ih => exact ih.tail h.1
  have fixedSwitch (e : H × H) (p : P) (hf : fixed e p) : Switching parasiteArc sig p := by
    rcases hf with ⟨_, hp⟩ | ⟨q, hpq, _, s, hs, _, _⟩
    · exact hp
    · exact ⟨q, s, hpq, hs⟩
  have fixedWindow (e : H × H) (p : P) (hf : fixed e p) :
      host e.1 < switch p ∧ switch p < host e.2 := by
    rcases hf with ⟨⟨he, _⟩, q, s, hpq, hs⟩ | ⟨q, hpq, _, s, hs, he, hi⟩
    · have hl := placementsValid.2 p q hpq
      rw [hs] at hl
      have h := (possible.2.1 p q s hpq hs).1
      simpa [TimingWindow, ← hl.2.1, he] using h
    · have h := (possible.2.1 p q s hpq hs).2
      simpa [TimingWindow, he, hi] using h
  have pinInfo (e : H × H) (p : P) (a : ℝ) (h : pins e p = some a) :
      fixed e p ∧ switch p = a := by
    by_cases hf : fixed e p
    · exact ⟨hf, by simpa [pins, hf] using h⟩
    · simp [pins, hf] at h
  have placeAlong (e : H × H) (arc : hostArc e.1 e.2) :
      ∃ times : P → ℝ,
        (∀ p, host e.1 < times p ∧ times p < host e.2) ∧
        (∀ p, fixed e p → times p = switch p) ∧
        (∀ p q, precedes e p q → times p < times q) := by
    obtain ⟨times, bounds, agrees, incr⟩ :=
      fill_interval (Relation.TransGen (precedes e))
        (fun _ _ _ a b => a.trans b) (fun p h => acyclic p (ancestry e h))
        (host e.1) (host e.2) (possible.1 _ _ arc) (pins e)
        (fun p a h => by
          obtain ⟨hf, rfl⟩ := pinInfo e p a h
          exact fixedWindow e p hf)
        (fun p q a b walk ha hb => by
          obtain ⟨hfp, rfl⟩ := pinInfo e p a ha
          obtain ⟨hfq, rfl⟩ := pinInfo e q b hb
          exact possible.2.2 p q (fixedSwitch e p hfp) (fixedSwitch e q hfq) (ancestry e walk))
    exact ⟨times, bounds, fun p h => agrees p _ (by simp [pins, h]),
      fun p q h => incr p q (.single h)⟩
  choose times bounds agrees incr using placeAlong
  let dates (p : P) :=
    if (image p).atEndpoint then host (image p).edge.2
    else times (image p).edge (placementsValid.1 p) p
  have interiorDate (e : H × H) (arc : hostArc e.1 e.2) (p : P)
      (hp : insideEdge e p) : dates p = times e arc p := by
    simp [dates, hp.1, hp.2]
  have window (p : P) : TimingWindow host (image p).edge (image p).atEndpoint (dates p) := by
    cases hp : (image p).atEndpoint
    · simpa [TimingWindow, dates, hp] using bounds (image p).edge (placementsValid.1 p) p
    · simp [TimingWindow, dates, hp, possible.1 _ _ (placementsValid.1 p)]
  have sameSwitch (p : P) (hp : Switching parasiteArc sig p) : dates p = switch p := by
    obtain ⟨q, s, hpq, hs⟩ := hp
    have hl := placementsValid.2 p q hpq
    rw [hs] at hl
    have group : insideEdge (image p).edge p := ⟨rfl, hl.2.2.1⟩
    exact (interiorDate (image p).edge (placementsValid.1 p) p group).trans
      (agrees (image p).edge (placementsValid.1 p) p (Or.inl ⟨group, ⟨q, s, hpq, hs⟩⟩))
  have alongHost {u v : H} (path : Relation.ReflTransGen hostArc u v) : host u ≤ host v := by
    induction path with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (possible.1 _ _ h).le
  have windowEnd {e : H × H} {mode : Bool} {t : ℝ} (hw : TimingWindow host e mode t) :
      t ≤ host e.2 := by
    cases mode <;> simp [TimingWindow] at hw
    · exact hw.2.le
    · exact hw.2.le
  have afterPath {e : H × H} {mode : Bool} {value : ℝ} {q : P}
      (hw : TimingWindow host e mode value)
      (path : Relation.ReflTransGen hostArc e.2 (image q).edge.1) : value < dates q :=
    ((windowEnd hw).trans (alongHost path)).trans_lt (window q).1
  refine ⟨dates, ⟨possible.1, ?_, window, ?_⟩, sameSwitch⟩
  · intro p q hpq
    have hl := placementsValid.2 p q hpq
    cases hs : sig p q with
    | none =>
        rw [hs] at hl
        rcases hl with ⟨hpi, he⟩ | path
        · cases hqi : (image q).atEndpoint
          · have gp : insideEdge (image p).edge p := ⟨rfl, hpi⟩
            have gq : insideEdge (image p).edge q := ⟨he.symm, hqi⟩
            rw [interiorDate _ (placementsValid.1 p) p gp,
              interiorDate _ (placementsValid.1 p) q gq]
            exact incr _ _ p q ⟨hpq, gq, Or.inl ⟨hs, gp⟩⟩
          · have sourceBound := (window p).2
            simp only [hpi, Bool.false_eq_true, ite_false] at sourceBound
            simpa [dates, hqi, ← he] using sourceBound
        · exact afterPath (window p) path
    | some s =>
        rw [hs] at hl
        have switched : Switching parasiteArc sig p := ⟨q, s, hpq, hs⟩
        have receive : TimingWindow host s.receiver s.atEndpoint (dates p) := by
          rw [sameSwitch p switched]
          exact (possible.2.1 p q s hpq hs).2
        rcases hl.2.2.2.2 with ⟨hsi, he⟩ | path
        · change s.atEndpoint = false at hsi
          change s.receiver = (image q).edge at he
          cases hqi : (image q).atEndpoint
          · have gq : insideEdge s.receiver q := ⟨he.symm, hqi⟩
            have flag : arrives s.receiver p q := ⟨s, hs, rfl, hsi⟩
            have hfixed : fixed s.receiver p := Or.inr ⟨q, hpq, gq, flag⟩
            have arc : hostArc s.receiver.1 s.receiver.2 := hl.1
            rw [sameSwitch p switched, ← agrees _ arc p hfixed, interiorDate _ arc q gq]
            exact incr _ arc p q ⟨hpq, gq, Or.inr flag⟩
          · have sourceBound := receive.2
            simp only [hsi, Bool.false_eq_true, ite_false] at sourceBound
            simpa [dates, hqi, ← he] using sourceBound
        · exact afterPath receive path
  · intro p q s hpq hs
    rw [sameSwitch p ⟨q, s, hpq, hs⟩]
    exact (possible.2.1 p q s hpq hs).2

theorem capped_timing_reduction {H P : Type} [Fintype H] [Fintype P]
    (hostArc : H → H → Prop) (parasiteArc : P → P → Prop)
    (acyclic : ∀ p, ¬ Relation.TransGen parasiteArc p p)
    (sig : Signature H P) (image : P → Placement H)
    (placementsValid : LocalChronology hostArc parasiteArc sig image) :
    (∃ host parasite, FullTiming hostArc parasiteArc sig image host parasite) ↔
      (∃ host switch, ReducedTiming hostArc parasiteArc sig host switch) := by
  constructor
  · rintro ⟨host, parasite, full⟩
    exact ⟨host, parasite, reduce_timing hostArc parasiteArc sig image placementsValid host parasite full⟩
  · rintro ⟨host, switch, possible⟩
    obtain ⟨parasite, full, _⟩ :=
      complete_signature hostArc parasiteArc acyclic sig image placementsValid host switch possible
    exact ⟨host, parasite, full⟩

theorem off_budget_charge (k d switched parents : Nat) (dup paidSwitch score : ℝ)
    (degree : 2 ≤ d) (more : k < switched) (nonnegative : 0 ≤ dup ∧ 0 ≤ paidSwitch)
    (charges : Charges d dup paidSwitch switched parents score) :
    LowerBound k d dup paidSwitch ≤ score := by
  have pd : 0 < d - 1 := by omega
  have quot : (k + d - 1) / (d - 1) ≤ parents := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul pd).mpr
    have hs := charges.1
    rw [Nat.succ_mul, Nat.mul_comm parents (d - 1)]
    omega
  have parentBound : (((k + d - 1) / (d - 1) : Nat) : ℝ) ≤ (parents : ℝ) := by
    exact_mod_cast quot
  have switchedBound : ((k + 1 : Nat) : ℝ) ≤ (switched : ℝ) := by exact_mod_cast more
  exact (add_le_add
    (mul_le_mul_of_nonneg_right switchedBound (add_nonneg nonnegative.1 nonnegative.2))
    (mul_le_mul_of_nonneg_right parentBound nonnegative.1)).trans charges.2

theorem unrestricted_bounds {Solution : Type} (switches : Solution → Nat) (cost : Solution → ℝ)
    (k : Nat) (cappedBest offBudget : ℝ)
    (best : ∃ r, switches r ≤ k ∧ cost r = cappedBest)
    (low : ∀ r, switches r ≤ k → cappedBest ≤ cost r)
    (outside : ∀ r, k < switches r → offBudget ≤ cost r) :
    (∀ r, min cappedBest offBudget ≤ cost r) ∧
      (offBudget ≥ cappedBest → ∃ r, cost r = cappedBest ∧ ∀ q, cost r ≤ cost q) := by
  have bound (r : Solution) : min cappedBest offBudget ≤ cost r := by
    by_cases h : switches r ≤ k
    · exact (min_le_left _ _).trans (low r h)
    · exact (min_le_right _ _).trans (outside r (Nat.lt_of_not_ge h))
  refine ⟨bound, ?_⟩
  intro h
  obtain ⟨r, _, hr⟩ := best
  exact ⟨r, hr, fun q => by simpa [hr, min_eq_left h] using bound q⟩

end BoundedSwitch
