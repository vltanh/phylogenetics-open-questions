import BestSplitCuts.Guarded

namespace BestSplitCuts
open scoped BigOperators

def dataDistance {V : Type*} [DecidableEq V] (adj : V → V → Bool) (a b : V) : ℚ :=
  if a = b then 0 else 5 + if adj a b then 1 else 0

/-- None is the common guard; a data residue is some a. -/
def extendedDistance {V : Type*} [DecidableEq V] (adj : V → V → Bool) :
    Option V → Option V → ℚ
  | none, none => 0
  | some a, some b => dataDistance adj a b
  | _, _ => 3

private theorem data_bounds {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (a b : V) : 0 ≤ dataDistance adj a b ∧ dataDistance adj a b ≤ 6 := by
  by_cases h : a = b
  · simp [dataDistance, h]
  · cases ha : adj a b <;> norm_num [dataDistance, h, ha]

private theorem data_triangle {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (a b c : V) : dataDistance adj a c ≤ dataDistance adj a b + dataDistance adj b c := by
  by_cases hab : a = b
  · subst b; simp [dataDistance]
  by_cases hbc : b = c
  · subst c; simp [dataDistance]
  by_cases hac : a = c
  · subst c
    cases h₁ : adj a b <;> cases h₂ : adj b a <;>
      norm_num [dataDistance, hab, Ne.symm hab, h₁, h₂]
  · cases h₁ : adj a b <;> cases h₂ : adj b c <;> cases h₃ : adj a c <;>
      norm_num [dataDistance, hab, hbc, hac, h₁, h₂, h₃]

/-- The growing alphabet, including its guard, has a genuine residue metric.
Data distances are5/6; every guard--data distance is3. -/
theorem extended_metric {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (hs : ∀ a b, adj a b = adj b a) :
    (∀ a : Option V, extendedDistance adj a a = 0) ∧
    (∀ a b : Option V, a ≠ b → 0 < extendedDistance adj a b) ∧
    (∀ a b : Option V, extendedDistance adj a b = extendedDistance adj b a) ∧
    (∀ a b c : Option V, extendedDistance adj a c ≤
      extendedDistance adj a b + extendedDistance adj b c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    cases a <;> simp [extendedDistance, dataDistance]
  · intro a b h
    cases a with
    | none => cases b <;> simp_all [extendedDistance]
    | some a =>
        cases b with
        | none => norm_num [extendedDistance]
        | some b =>
            have hab : a ≠ b := by intro heq; exact h (congrArg some heq)
            cases ha : adj a b <;> norm_num [extendedDistance, dataDistance, hab, ha]
  · intro a b
    cases a with
    | none => cases b <;> rfl
    | some a =>
        cases b with
        | none => rfl
        | some b =>
            by_cases h : a = b
            · subst b
              simp [extendedDistance, dataDistance]
            · simp [extendedDistance, dataDistance, h, Ne.symm h, hs a b]
  · intro a b c
    cases a with
    | none =>
        cases b with
        | none => cases c <;> norm_num [extendedDistance]
        | some b =>
            cases c with
            | none => norm_num [extendedDistance]
            | some c =>
                have h := (data_bounds adj b c).1
                simp only [extendedDistance]
                linarith
    | some a =>
        cases b with
        | none =>
            cases c with
            | none => norm_num [extendedDistance]
            | some c =>
                have h := (data_bounds adj a c).2
                simp only [extendedDistance]
                linarith
        | some b =>
            cases c with
            | none =>
                have h := (data_bounds adj a b).1
                simp only [extendedDistance]
                linarith
            | some c => exact data_triangle adj a b c

def genericAt {V : Type*} (a : V) (i : ℕ) : Option V := if i = 0 then some a else none

/-- Outer none is a gap; some none is the guard residue. -/
def genericEmit {V : Type*} (a : V) (side : Bool) (i j : ℕ) : Move → Option (Option V)
  | .H => if side then some (genericAt a i) else none
  | .V => if side then none else some (genericAt a j)
  | .D => some (genericAt a (if side then i else j))

def genericEmittedCost {V : Type*} [DecidableEq V] (adj : V → V → Bool) :
    Option (Option V) → Option (Option V) → ℚ
  | none, none => 0
  | some a, some b => extendedDistance adj a b
  | _, _ => 1

def genericPairCost {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (a b : V) (sa sb : Bool) (i j : ℕ) : List Move → ℚ
  | [] => 0
  | d :: p => genericEmittedCost adj (genericEmit a sa i j d) (genericEmit b sb i j d) +
      match d with
      | .H => genericPairCost adj a b sa sb (i+1) j p
      | .V => genericPairCost adj a b sa sb i (j+1) p
      | .D => genericPairCost adj a b sa sb (i+1) (j+1) p

/-- Raw symbolic evaluation for arbitrary data residues, not only finite examples. -/
theorem generic_pair_values {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (a b : V) (sa sb : Bool) :
    genericPairCost adj a b sa sb 0 0 [.D,.D] = dataDistance adj a b ∧
    genericPairCost adj a b sa sb 0 0 [.H,.D,.V] =
      dataDistance adj a b - (dataDistance adj a b - 5) * cutBit sa sb ∧
    genericPairCost adj a b sa sb 0 0 [.V,.D,.H] =
      dataDistance adj a b - (dataDistance adj a b - 5) * cutBit sa sb := by
  cases sa <;> cases sb <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [genericPairCost, genericEmittedCost, genericEmit, genericAt,
      extendedDistance, cutBit] <;> ring

/-- Algebraic auxiliary only: its effective two-gap cost5 equals the true
guarded crossing cost1+3+1. The actual model still has gap cost one. -/
def virtualGuardModel (n : ℕ) (adj : Fin n → Fin n → Bool) :
    PairModel (Fin n) (Fin n × Fin n) :=
  ⟨Prod.fst, Prod.snd, fun p => if p.1 < p.2 then 1 else 0,
    fun p => dataDistance adj p.1 p.2, 5/2⟩

def unweightedGuardCost (n : ℕ) (adj : Fin n → Fin n → Bool)
    (x : Fin n → Bool) (p : List Move) : ℚ :=
  ∑ e : Fin n × Fin n, (if e.1 < e.2 then (1 : ℚ) else 0) *
    genericPairCost adj e.1 e.2 (x e.1) (x e.2) 0 0 p

theorem unweighted_guard_costs (n : ℕ) (adj : Fin n → Fin n → Bool) (x : Fin n → Bool) :
    unweightedGuardCost n adj x [.D,.D] = literalCost (virtualGuardModel n adj) x [.D] ∧
    unweightedGuardCost n adj x [.H,.D,.V] = literalCost (virtualGuardModel n adj) x [.H,.V] ∧
    unweightedGuardCost n adj x [.V,.D,.H] = literalCost (virtualGuardModel n adj) x [.V,.H] := by
  refine ⟨?_, ?_, ?_⟩
  · unfold unweightedGuardCost literalCost
    apply Finset.sum_congr rfl
    intro e _
    rw [(generic_pair_values _ _ _ _ _).1]
    simp [virtualGuardModel, firstTime]
  · unfold unweightedGuardCost literalCost
    apply Finset.sum_congr rfl
    intro e _
    rw [(generic_pair_values _ _ _ _ _).2.1]
    cases h₁ : x e.1 <;> cases h₂ : x e.2 <;>
      simp [virtualGuardModel, firstTime, cutBit, h₁, h₂] <;> ring
  · unfold unweightedGuardCost literalCost
    apply Finset.sum_congr rfl
    intro e _
    rw [(generic_pair_values _ _ _ _ _).2.2]
    cases h₁ : x e.1 <;> cases h₂ : x e.2 <;>
      simp [virtualGuardModel, firstTime, cutBit, h₁, h₂] <;> ring

theorem unweighted_guard_gain (n : ℕ) (adj : Fin n → Fin n → Bool) (x : Fin n → Bool) :
    cutGain (virtualGuardModel n adj) x = graphCut n adj x := by
  unfold cutGain graphCut
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e.1 < e.2
  · have hn : e.1 ≠ e.2 := ne_of_lt h
    cases ha : adj e.1 e.2 <;> norm_num [virtualGuardModel, dataDistance, h, hn, ha]
  · simp [virtualGuardModel, h]

theorem unweighted_guard_path_values (n : ℕ) (adj : Fin n → Fin n → Bool)
    (x : Fin n → Bool) :
    unweightedGuardCost n adj x [.D,.D] = baseline (virtualGuardModel n adj) ∧
    unweightedGuardCost n adj x [.H,.D,.V] =
      baseline (virtualGuardModel n adj) - graphCut n adj x ∧
    unweightedGuardCost n adj x [.V,.D,.H] =
      baseline (virtualGuardModel n adj) - graphCut n adj x := by
  simpa only [diagonal_cost, (separated_cost (virtualGuardModel n adj) x).1,
    (separated_cost (virtualGuardModel n adj) x).2, unweighted_guard_gain] using
    unweighted_guard_costs n adj x

/-- Exact equality of all attainable fixed-split costs across the two encodings. -/
theorem unweighted_guard_transfer (n : ℕ) (adj : Fin n → Fin n → Bool)
    (x : Fin n → Bool) (t : ℚ) :
    (∃ p, Legal p ∧ literalCost (virtualGuardModel n adj) x p ≤ t) ↔
    (∃ p, GuardLegal p ∧ unweightedGuardCost n adj x p ≤ t) := by
  have hc := unweighted_guard_costs n adj x
  constructor
  · rintro ⟨p, hp, hv⟩
    rcases (legal_words p).mp hp with rfl | rfl | rfl
    · exact ⟨[.D,.D], by simp [GuardLegal, consumed, allowed], by simpa only [hc.1] using hv⟩
    · exact ⟨[.H,.D,.V], by simp [GuardLegal, consumed, allowed], by simpa only [hc.2.1] using hv⟩
    · exact ⟨[.V,.D,.H], by simp [GuardLegal, consumed, allowed], by simpa only [hc.2.2] using hv⟩
  · rintro ⟨p, hp, hv⟩
    rcases (guard_legal_words p).mp hp with rfl | rfl | rfl
    · exact ⟨[.D], rfl, by simpa only [hc.1] using hv⟩
    · exact ⟨[.H,.V], rfl, by simpa only [hc.2.1] using hv⟩
    · exact ⟨[.V,.H], rfl, by simpa only [hc.2.2] using hv⟩

/-- Unweighted hardness without opposite adjacent gaps; the data alphabet and
its metric are input-dependent, while the true gap cost remains one. -/
theorem unweighted_guard_threshold (n : ℕ) (adj : Fin n → Fin n → Bool)
    (k : ℚ) (hk : 0 < k) :
    (∃ x : Fin n → Bool, k ≤ graphCut n adj x) ↔
    (∃ x : Fin n → Bool, Proper x ∧ ∃ p, GuardLegal p ∧
      unweightedGuardCost n adj x p ≤ baseline (virtualGuardModel n adj) - k) := by
  simpa only [unweighted_guard_gain, unweighted_guard_transfer] using
    positive_threshold (virtualGuardModel n adj) k hk

end BestSplitCuts
