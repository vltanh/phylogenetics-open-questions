module

public import Mathlib

@[expose] public section

namespace AnchoredAnnealingChallenge

open scoped BigOperators
noncomputable section

inductive Direction where
  | matched
  | left
  | right
deriving DecidableEq

abbrev Column (r : ℕ) (α : Type) := Fin r → Option α
abbrev Alignment (r : ℕ) (α : Type) := List (Column r α)
abbrev Pair (r : ℕ) := Fin r × Fin r

structure Scoring (r : ℕ) (α : Type) where
  base : Pair r → Option α → Option α → ℝ
  opensLeft : Pair r → ℝ
  opensRight : Pair r → ℝ
  leftNonnegative : ∀ p, 0 ≤ opensLeft p
  rightNonnegative : ∀ p, 0 ≤ opensRight p

def pairSet (r : ℕ) : Finset (Pair r) :=
  Finset.univ.filter (fun p : Pair r => p.1 < p.2)

def direction {r : ℕ} {α : Type} (p : Pair r) (c : Column r α) : Option Direction :=
  match c p.1, c p.2 with
  | none, none => none
  | some _, none => some .left
  | none, some _ => some .right
  | some _, some _ => some .matched

def openCost {r : ℕ} {α : Type} (m : Scoring r α) (p : Pair r) : Direction → ℝ
  | .matched => 0
  | .left => m.opensLeft p
  | .right => m.opensRight p

def pairCost {r : ℕ} {α : Type} (m : Scoring r α) (p : Pair r) :
    Direction → Alignment r α → ℝ
  | _, [] => 0
  | prev, col :: rest =>
    match direction p col with
    | none => pairCost m p prev rest
    | some current =>
      m.base p (col p.1) (col p.2) +
        (if current = prev then 0 else openCost m p current) +
        pairCost m p current rest

def scoreFrom {r : ℕ} {α : Type} (m : Scoring r α)
    (incoming : Pair r → Direction) (a : Alignment r α) : ℝ :=
  ∑ p ∈ pairSet r, pairCost m p (incoming p) a

def score {r : ℕ} {α : Type} (m : Scoring r α) (a : Alignment r α) : ℝ :=
  scoreFrom m (fun _ => .matched) a

def active {r : ℕ} {α : Type} (m : Scoring r α) (p : Pair r) : Prop :=
  0 < m.opensLeft p ∨ 0 < m.opensRight p

def coversActive {r : ℕ} {α : Type} (m : Scoring r α) (anchor : Alignment r α) : Prop :=
  ∀ p ∈ pairSet r, active m p → ∃ col ∈ anchor, (direction p col).isSome = true

def anchorHistory {r : ℕ} {α : Type} (m : Scoring r α)
    (anchor : Alignment r α) (p : Pair r) : Direction := by
  classical
  exact if active m p then
    (((anchor.filterMap (direction p)).getLast?).getD .matched)
  else .matched

def compatible {r : ℕ} {α : Type} (words : Fin r → List α)
    (width : ℕ) (a : Alignment r α) : Prop :=
  a.length = width ∧ ∀ i, a.filterMap (fun col => col i) = words i

def separating {r : ℕ} {α : Type} (m : Scoring r α) (anchor : Alignment r α) : Prop :=
  ∀ (leftWords rightWords : Fin r → List α) (leftWidth rightWidth : ℕ),
    ∃ f h : Alignment r α → ℝ,
      ∀ left right, compatible leftWords leftWidth left → compatible rightWords rightWidth right →
        score m (left ++ anchor ++ right) = f left + h right

private def history {r : ℕ} {α : Type} (p : Pair r) (a : Alignment r α)
    (prev : Direction) : Direction :=
  ((a.filterMap (direction p)).getLast?).getD prev

private theorem history_cons {r : ℕ} {α : Type} (p : Pair r) (c : Column r α)
    (a : Alignment r α) (prev : Direction) :
    history p (c :: a) prev = history p a ((direction p c).getD prev) := by
  cases h : direction p c with
  | none => simp [history, h]
  | some d =>
    cases ha : a.filterMap (direction p) with
    | nil => simp [history, h, ha]
    | cons first rest =>
      simp only [history, List.filterMap_cons, h, ha, List.getLast?_cons_cons, Option.getD_some]
      cases hl : (first :: rest).getLast? with
      | none =>
        have hempty := List.getLast?_eq_none_iff.mp hl
        simp at hempty
      | some _ => rfl

private theorem history_append {r : ℕ} {α : Type} (p : Pair r) (left right : Alignment r α)
    (prev : Direction) :
    history p (left ++ right) prev = history p right (history p left prev) := by
  induction left generalizing prev with
  | nil => simp [history]
  | cons c rest ih => rw [List.cons_append, history_cons, ih, history_cons]

private theorem pair_append {r : ℕ} {α : Type} (m : Scoring r α) (p : Pair r)
    (left right : Alignment r α) (prev : Direction) :
    pairCost m p prev (left ++ right) =
      pairCost m p prev left + pairCost m p (history p left prev) right := by
  induction left generalizing prev with
  | nil => simp [pairCost, history]
  | cons c rest ih =>
    rw [List.cons_append, history_cons]
    cases h : direction p c <;> simp [pairCost, h, ih, add_assoc]

private theorem inactive_cost {r : ℕ} {α : Type} (m : Scoring r α) (p : Pair r)
    (inactive : ¬ active m p) (a : Alignment r α) (d e : Direction) :
    pairCost m p d a = pairCost m p e a := by
  have hl : m.opensLeft p = 0 := le_antisymm (le_of_not_gt (fun h => inactive (.inl h))) (m.leftNonnegative p)
  have hr : m.opensRight p = 0 := le_antisymm (le_of_not_gt (fun h => inactive (.inr h))) (m.rightNonnegative p)
  have hz (current : Direction) : openCost m p current = 0 := by
    cases current <;> simp [openCost, hl, hr]
  cases a with
  | nil => rfl
  | cons c rest =>
    cases h : direction p c
    · simp only [pairCost, h]
      -- The remaining columns still have zero opening charges.
      induction rest with
      | nil => rfl
      | cons c rest ih =>
        cases hc : direction p c <;> simp [pairCost, hc, hz, ih]
    · simp [pairCost, h, hz]

private theorem anchor_resets {r : ℕ} {α : Type} (m : Scoring r α) (p : Pair r)
    (anchor : Alignment r α) (covers : coversActive m anchor)
    (hp : p ∈ pairSet r) (ha : active m p) (d : Direction) :
    history p anchor d = anchorHistory m anchor p := by
  classical
  obtain ⟨c, hc, hdir⟩ := covers p hp ha
  have ne : anchor.filterMap (direction p) ≠ [] := by
    cases h : direction p c with
    | none => simp [h] at hdir
    | some x =>
      have hx := List.mem_filterMap.mpr ⟨c, hc, h⟩
      exact fun hn => by rw [hn] at hx; exact List.not_mem_nil hx
  unfold history anchorHistory
  rw [ite_eq_left ha]
  cases hl : (anchor.filterMap (direction p)).getLast? with
  | none => exact (ne (List.getLast?_eq_none_iff.mp hl)).elim
  | some x => rfl

private theorem scoreFrom_splice {r : ℕ} {α : Type} (m : Scoring r α)
    (incoming : Pair r → Direction) (left anchor right : Alignment r α)
    (covers : coversActive m anchor) :
    scoreFrom m incoming ((left ++ anchor) ++ right) =
      scoreFrom m incoming (left ++ anchor) + scoreFrom m (anchorHistory m anchor) right := by
  unfold scoreFrom
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [pair_append, history_append]
  by_cases ha : active m p
  · rw [anchor_resets m p anchor covers hp ha]
  · rw [inactive_cost m p ha right _ (anchorHistory m anchor p)]

theorem splice_score {r : ℕ} {α : Type} (m : Scoring r α)
    (left anchor right : Alignment r α) (covers : coversActive m anchor) :
    score m (left ++ anchor ++ right) =
      score m (left ++ anchor) + scoreFrom m (anchorHistory m anchor) right := by
  exact scoreFrom_splice m _ left anchor right covers

private def projectCol {r : ℕ} {α : Type} (p : Pair r) (c : Column r α) :
    Option (Option α × Option α) :=
  match c p.1, c p.2 with
  | none, none => none
  | u, v => some (u, v)

private def projection {r : ℕ} {α : Type} (p : Pair r) (a : Alignment r α) :
    List (Option α × Option α) :=
  a.filterMap (projectCol p)

private def projectedCost {r : ℕ} {α : Type} (m : Scoring r α) (p : Pair r) :
    Direction → List (Option α × Option α) → ℝ
  | _, [] => 0
  | prev, uv :: rest =>
    let current := match uv.1, uv.2 with
      | some _, none => Direction.left
      | none, some _ => Direction.right
      | _, _ => Direction.matched
    m.base p uv.1 uv.2 + (if current = prev then 0 else openCost m p current) +
      projectedCost m p current rest

private theorem pairCost_projection {r : ℕ} {α : Type} (m : Scoring r α)
    (p : Pair r) (a : Alignment r α) (prev : Direction) :
    pairCost m p prev a = projectedCost m p prev (projection p a) := by
  induction a generalizing prev with
  | nil => rfl
  | cons c rest ih =>
    cases h₁ : c p.1 <;> cases h₂ : c p.2 <;>
      simp [pairCost, direction, projectCol, projection, projectedCost, h₁, h₂, ih]

private def together {r : ℕ} {α : Type} (p : Pair r) (a : α) : Alignment r α :=
  [fun i => if i = p.1 ∨ i = p.2 then some a else none, fun _ => none]

private def apart {r : ℕ} {α : Type} (p : Pair r) (a : α) (reverse : Bool) :
    Alignment r α :=
  let l : Column r α := fun i => if i = p.1 then some a else none
  let r' : Column r α := fun i => if i = p.2 then some a else none
  if reverse then [r', l] else [l, r']

private def oneEach {r : ℕ} {α : Type} (p : Pair r) (a : α) (i : Fin r) : List α :=
  if i = p.1 ∨ i = p.2 then [a] else []

private theorem together_compatible {r : ℕ} {α : Type} (p : Pair r) (a : α) :
    compatible (oneEach p a) 2 (together p a) := by
  refine ⟨rfl, fun i => ?_⟩
  by_cases h : i = p.1 ∨ i = p.2 <;> simp [together, oneEach, h]

private theorem apart_compatible {r : ℕ} {α : Type} {p : Pair r} (h : p.1 ≠ p.2)
    (a : α) (reverse : Bool) : compatible (oneEach p a) 2 (apart p a reverse) := by
  cases reverse <;> refine ⟨rfl, fun i => ?_⟩ <;>
    by_cases hi : i = p.1 <;> by_cases hj : i = p.2 <;> simp_all [apart, oneEach]

private theorem other_projection {r : ℕ} {α : Type} {p q : Pair r}
    (hp : p.1 < p.2) (hq : q.1 < q.2) (hne : q ≠ p) (a : α) (reverse : Bool) :
    projection q (apart p a reverse) = projection q (together p a) := by
  have pr : p.1 ≠ p.2 := ne_of_lt hp
  have qr : q.1 ≠ q.2 := ne_of_lt hq
  have noBoth : ¬ ((q.1 = p.1 ∨ q.2 = p.1) ∧ (q.1 = p.2 ∨ q.2 = p.2)) := by
    rintro ⟨h₁ | h₁, h₂ | h₂⟩
    · exact pr (h₁.symm.trans h₂)
    · exact hne (Prod.ext h₁ h₂)
    · rw [h₂, h₁] at hq
      exact (not_lt_of_gt hp) hq
    · exact pr (h₁.symm.trans h₂)
  cases reverse <;>
    by_cases h₁ : q.1 = p.1 <;> by_cases h₂ : q.1 = p.2 <;>
    by_cases h₃ : q.2 = p.1 <;> by_cases h₄ : q.2 = p.2 <;>
    simp_all [projection, projectCol, apart, together]

private theorem empty_projection {r : ℕ} {α : Type} (p : Pair r) (anchor : Alignment r α)
    (h : ∀ c ∈ anchor, direction p c = none) : projection p anchor = [] := by
  induction anchor with
  | nil => rfl
  | cons c cs ih =>
    have hh := h c (by simp)
    have tail := ih (fun c hc => h c (by simp [hc]))
    cases h₁ : c p.1 <;> cases h₂ : c p.2 <;>
      simp_all [direction, projection, projectCol]

private theorem uncovered_difference {r : ℕ} {α : Type} (m : Scoring r α)
    (p : Pair r) (hp : p ∈ pairSet r) (anchor : Alignment r α)
    (hempty : projection p anchor = []) (a : α) (reverse : Bool) :
    score m (apart p a reverse ++ anchor ++ apart p a (!reverse)) -
        score m (apart p a reverse ++ anchor ++ together p a) -
        score m (together p a ++ anchor ++ apart p a (!reverse)) +
        score m (together p a ++ anchor ++ together p a) =
      -(if reverse then m.opensLeft p else m.opensRight p) := by
  have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have pname : p.1 ≠ p.2 := ne_of_lt hp'
  simp only [score, scoreFrom, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem p hp]
  · simp only [pairCost_projection, projection, List.filterMap_append]
    unfold projection at hempty
    rw [hempty]
    have hgap : List.filterMap (projectCol p) [fun _ => (none : Option α)] = [] := rfl
    cases reverse <;>
      simp [apart, together, pname, Ne.symm pname, projectCol, projectedCost, openCost, hgap] <;> ring
  · intro q hq hne
    have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have hleft := other_projection hp' hq' hne a reverse
    have hright := other_projection hp' hq' hne a (!reverse)
    simp only [pairCost_projection]
    simp only [projection, List.filterMap_append] at hleft hright ⊢
    rw [hleft, hright]
    ring

theorem natural_gap_separator_iff {r : ℕ} {α : Type} [Nonempty α]
    (m : Scoring r α) (anchor : Alignment r α) :
    separating m anchor ↔ coversActive m anchor := by
  classical
  constructor
  · intro sep p hp ha
    by_contra! missing
    have hempty : projection p anchor = [] := empty_projection p anchor (by
      intro c hc
      specialize missing c hc
      cases h : direction p c <;> simp_all)
    let a : α := Classical.choice inferInstance
    let reverse : Bool := decide (0 < m.opensLeft p)
    have positive : 0 < if reverse then m.opensLeft p else m.opensRight p := by
      by_cases hl : 0 < m.opensLeft p
      · simp [reverse, hl]
      · have hr : 0 < m.opensRight p := ha.resolve_left hl
        simpa [reverse, hl]
    have hpair : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    obtain ⟨f, g, hsep⟩ := sep (oneEach p a) (oneEach p a) 2 2
    have u0 := together_compatible p a
    have u1 := apart_compatible hpair a reverse
    have v1 := apart_compatible hpair a (!reverse)
    have mixed := uncovered_difference m p hp anchor hempty a reverse
    rw [hsep _ _ u1 v1, hsep _ _ u1 u0, hsep _ _ u0 v1, hsep _ _ u0 u0] at mixed
    linarith
  · intro covers _ _ _ _
    exact ⟨fun left => score m (left ++ anchor), scoreFrom m (anchorHistory m anchor),
      fun left right _ _ => splice_score m left anchor right covers⟩

def alternatingConcat {r : ℕ} {α : Type} (pieces : List (Alignment r α × Alignment r α))
    (last : Alignment r α) : Alignment r α :=
  (pieces.flatMap (fun piece => piece.1 ++ piece.2)) ++ last

def localTotal {r : ℕ} {α : Type} (m : Scoring r α) :
    (Pair r → Direction) → List (Alignment r α × Alignment r α) → Alignment r α → ℝ
  | incoming, [], last => scoreFrom m incoming last
  | incoming, (interval, anchor) :: rest, last =>
    scoreFrom m incoming (interval ++ anchor) +
      localTotal m (anchorHistory m anchor) rest last

theorem interval_score_sum {r : ℕ} {α : Type} (m : Scoring r α)
    (pieces : List (Alignment r α × Alignment r α)) (last : Alignment r α)
    (covers : ∀ piece ∈ pieces, coversActive m piece.2) :
    score m (alternatingConcat pieces last) = localTotal m (fun _ => .matched) pieces last := by
  suffices ∀ incoming, scoreFrom m incoming (alternatingConcat pieces last) =
      localTotal m incoming pieces last by exact this _
  induction pieces with
  | nil => intro incoming; rfl
  | cons piece rest ih =>
    intro incoming
    have h := covers piece (by simp)
    have hr : ∀ a ∈ rest, coversActive m a.2 := fun a ha => covers a (by simp [ha])
    have hcat : alternatingConcat (piece :: rest) last =
        (piece.1 ++ piece.2) ++ alternatingConcat rest last := by
      simp [alternatingConcat, List.append_assoc]
    rw [hcat, scoreFrom_splice m _ _ _ _ h, ih hr]
    rfl

def patch {b : ℕ} {State : Type} (update : Fin b → State → State)
    (state : Fin b → State) (i : Fin b) : Fin b → State :=
  fun j => if j = i then update i (state i) else state j

theorem independent_serial_round {b : ℕ} {State : Type}
    (update : Fin b → State → State) (state : Fin b → State) (order : List (Fin b))
    (everyOnce : order.Perm (List.finRange b)) :
    order.foldl (patch update) state = fun i => update i (state i) := by
  classical
  have atIndex (xs : List (Fin b)) (hx : xs.Nodup) (s : Fin b → State) (j : Fin b) :
      xs.foldl (patch update) s j = if j ∈ xs then update j (s j) else s j := by
    induction xs generalizing s with
    | nil => simp
    | cons i rest ih =>
      rw [List.foldl_cons, ih (List.nodup_cons.mp hx).2]
      by_cases h : j = i
      · subst j
        simp [patch, (List.nodup_cons.mp hx).1]
      · simp [patch, h]
  funext j
  have hj : j ∈ order := everyOnce.mem_iff.mpr (List.mem_finRange j)
  rw [atIndex order (everyOnce.nodup_iff.mpr (List.nodup_finRange _)), ite_eq_left hj]

abbrev ExtendedCost := WithTop ℝ

def budgetTable : List (ℕ → ExtendedCost) → ℕ → ExtendedCost
  | [], _ => 0
  | block :: rest, budget =>
    (Finset.range (budget + 1)).inf (fun d => block d + budgetTable rest (budget - d))

def admissibleAllocationCosts (localCosts : List (ℕ → ExtendedCost))
    (budget : ℕ) : Set ExtendedCost :=
  { c | ∃ widths : List ℕ, widths.length = localCosts.length ∧ widths.sum ≤ budget ∧
      c = (List.zipWith (fun f d => f d) localCosts widths).sum }

theorem shared_width_recurrence_exact (localCosts : List (ℕ → ExtendedCost)) (budget : ℕ) :
    IsLeast (admissibleAllocationCosts localCosts budget) (budgetTable localCosts budget) := by
  induction localCosts generalizing budget with
  | nil =>
    refine ⟨⟨[], rfl, by simp, rfl⟩, ?_⟩
    rintro c ⟨widths, hlen, _, rfl⟩
    have hwidths : widths = [] := List.length_eq_zero_iff.mp hlen
    simp [hwidths, budgetTable]
  | cons f rest ih =>
    let value (d : ℕ) := f d + budgetTable rest (budget - d)
    have hnon : (Finset.range (budget + 1)).Nonempty := ⟨0, by simp⟩
    obtain ⟨d, hd, hmin⟩ := Finset.exists_mem_eq_inf _ hnon value
    have hd' : d ≤ budget := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    change IsLeast (admissibleAllocationCosts (f :: rest) budget) ((Finset.range (budget + 1)).inf value)
    constructor
    · obtain ⟨widths, hlen, hsum, heq⟩ := (ih (budget - d)).1
      refine ⟨d :: widths, by simp [hlen], ?_, ?_⟩
      · simp only [List.sum_cons]
        omega
      · rw [hmin]
        unfold value
        rw [heq]
        rfl
    · rintro c ⟨widths, hlen, hsum, rfl⟩
      cases widths with
      | nil => simp at hlen
      | cons w ws =>
        simp only [List.length_cons] at hlen
        simp only [List.sum_cons] at hsum
        have hw : w ∈ Finset.range (budget + 1) := Finset.mem_range.mpr (by omega)
        have lower := (ih (budget - w)).2
          (show (List.zipWith (fun g e => g e) rest ws).sum ∈
              admissibleAllocationCosts rest (budget - w) from ⟨ws, by omega, by omega, rfl⟩)
        apply (Finset.inf_le (f := value) hw).trans
        simpa [value, List.zipWith, add_comm] using (add_le_add_left lower (f w))

end

end AnchoredAnnealingChallenge
