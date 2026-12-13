module

public import Mathlib

/-! A normalized gain--loss completion characterizes unconstrained-topology CPPP.
The file compares the safe deletion of unconflicted columns and the scopes of two exact reductions:
Horn-satisfiability by flexible event forests and 2-SAT by concrete column alternatives. -/

@[expose] public section

namespace ConstrainedCompletion

variable {S C E : Type} [DecidableEq S]

structure Instance (S C : Type) where
  positive : C → Finset S
  eligible : C → Finset S

def Instance.Valid (I : Instance S C) : Prop :=
  ∀ c, Disjoint (I.positive c) (I.eligible c)

def Compatible (A B : Finset S) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def Extent (I : Instance S C) (L : C → Finset S) (c : C) (gain : Bool) : Finset S :=
  if gain then I.positive c ∪ L c else L c

def NormalizedCompletion (I : Instance S C) (L : C → Finset S) : Prop :=
  (∀ c, L c ⊆ I.eligible c ∧ (I.positive c = ∅ → L c = ∅)) ∧
    ∀ c d (gain gain' : Bool), Compatible (Extent I L c gain) (Extent I L d gain')

def ParentForest {E : Type} (p : E → Option E) : Prop :=
  ∀ e, ∃ n, Function.iterate (fun x : Option E => x.bind p) n (some e) = none

def Below {E : Type} (p : E → Option E) (child ancestor : E) : Prop :=
  Relation.TransGen (fun x y => p x = some y) child ancestor

structure History (S C : Type) (nodes : ℕ) where
  parent : Fin nodes → Option (Fin nodes)
  observed : S → Fin nodes
  event : C → Bool → Option (Fin nodes)

def History.Seen {nodes : ℕ} (H : History S C nodes) (c : C) (gain : Bool)
    (s : S) : Prop :=
  ∃ v, H.event c gain = some v ∧
    (H.observed s = v ∨ Below H.parent (H.observed s) v)

def History.Realizes {nodes : ℕ} (H : History S C nodes) (I : Instance S C) : Prop :=
  0 < nodes ∧
  (∀ v, H.parent v = none ↔ v.val = 0) ∧
  (∀ u v, H.parent v = some u → u.val < v.val) ∧
  (∀ c eventKind v, H.event c eventKind = some v → 0 < v.val) ∧
  (∀ v, 0 < v.val → ∃ c eventKind, H.event c eventKind = some v) ∧
  (∀ c v, H.event c false = some v →
    ∃ u, H.event c true = some u ∧ Below H.parent v u) ∧
  (∀ c s, s ∈ I.positive c ↔ H.Seen c true s ∧ ¬ H.Seen c false s) ∧
  ∀ c s, s ∉ I.positive c → s ∉ I.eligible c → ¬ H.Seen c true s

def Feasible (I : Instance S C) : Prop :=
  ∃ nodes (H : History S C nodes), H.Realizes I

def Unconflicted (I : Instance S C) (c : C) : Prop :=
  ∀ d, Compatible (I.positive c) (I.positive d)

def Instance.Restrict (I : Instance S C) (keep : C → Prop) : Instance S {c // keep c} :=
  ⟨fun c => I.positive c.val, fun c => I.eligible c.val⟩

def Retained (I : Instance S C) : Instance S {c // ¬ Unconflicted I c} :=
  I.Restrict (fun c => ¬ Unconflicted I c)

def Flexible (I : Instance S C) (c : C) : Prop :=
  (I.positive c).Nonempty ∧ (I.eligible c).Nonempty

abbrev FlexEvent (I : Instance S C) := {c // Flexible I c} × Bool

def FixedLaminar (I : Instance S C) : Prop :=
  ∀ c d, ¬ Flexible I c → ¬ Flexible I d → Compatible (I.positive c) (I.positive d)

structure HornAssignment (S C E : Type) where
  member : E → S → Prop
  inside : E → C → Prop
  outside : E → C → Prop

/-- Unit clauses, event relations, and the two indicator clauses per event and fixed cluster. -/
def HornModel (I : Instance S C) (p : FlexEvent I → Option (FlexEvent I))
    (t : HornAssignment S C (FlexEvent I)) : Prop :=
  (∀ (c : {c // Flexible I c}) s,
    (s ∈ I.positive c.val → t.member (c, true) s ∧ ¬ t.member (c, false) s) ∧
    (s ∈ I.eligible c.val → (t.member (c, true) s ↔ t.member (c, false) s)) ∧
    (s ∉ I.positive c.val → s ∉ I.eligible c.val →
      ¬ t.member (c, true) s ∧ ¬ t.member (c, false) s)) ∧
  (∀ e f s, Below p e f → t.member e s → t.member f s) ∧
  (∀ e f s, e ≠ f → ¬ Below p e f → ¬ Below p f e →
    t.member e s → t.member f s → False) ∧
  (∀ e c s, ¬ Flexible I c → s ∈ I.positive c → t.member e s → t.inside e c) ∧
  (∀ e c s, ¬ Flexible I c → s ∉ I.positive c → t.member e s → t.outside e c) ∧
  ∀ e c s, ¬ Flexible I c → s ∈ I.positive c →
    t.inside e c → t.outside e c → t.member e s

/-- All forbidden pairs of choices of concrete loss extents form the 2-CNF. -/
def ChoiceModel (I : Instance S C) (optionLoss : C → Bool → Finset S) (z : C → Bool) : Prop :=
  ∀ c d (a b gain gain' : Bool), c ≠ d →
    ¬ Compatible (Extent I (fun x => optionLoss x a) c gain)
      (Extent I (fun x => optionLoss x b) d gain') →
    z c ≠ a ∨ z d ≠ b

noncomputable def SparseLoss (I : Instance S C) (c : C) (b : Bool) : Finset S := by
  classical
  exact if b = true ∧ (I.positive c).Nonempty then I.eligible c else ∅

def Exceptional (I : Instance S C) (c : C) : Prop :=
  (I.positive c).Nonempty ∧ 1 < (I.eligible c).card

noncomputable def ConditionedLoss (I : Instance S C) (fixedLoss : C → Finset S)
    (c : C) (b : Bool) : Finset S := by
  classical
  exact if Exceptional I c then fixedLoss c else SparseLoss I c b

end ConstrainedCompletion

namespace ConstrainedCompletionChallenge

open ConstrainedCompletion

variable {S C : Type} [Fintype S] [DecidableEq S]

/-- Theorem 1. A signed rooted history is equivalent to a normalized laminar completion. -/
theorem laminar_iff (I : Instance S C) (valid : I.Valid) :
    Feasible I ↔ ∃ L, NormalizedCompletion I L := by
  sorry

/-- Theorem 2. Reinsertion preserves empty loss extents and makes the new character irreversible. -/
theorem reinsert_unconflicted (I : Instance S C) (valid : I.Valid) (c : C)
    (isolated : Unconflicted I c) (L : {d : C // d ≠ c} → Finset S)
    (completed : NormalizedCompletion (I.Restrict (fun d => d ≠ c)) L) :
    ∃ L' : C → Finset S, NormalizedCompletion I L' ∧ L' c = ∅ ∧
      ∀ d : {d : C // d ≠ c}, L d = ∅ → L' d.val = ∅ := by
  sorry

/-- Theorem 2. Simultaneous deletion and irreversible reinsertion. -/
theorem delete_unconflicted (I : Instance S C) (valid : I.Valid) :
    Feasible I ↔ Feasible (Retained I) := by
  sorry

/-- Theorem 3. One rooted parent map and its Horn clauses are equivalent to a completion. -/
theorem event_forest_iff (I : Instance S C) (valid : I.Valid) :
    Feasible I ↔
      FixedLaminar (Retained I) ∧
        ∃ p : FlexEvent (Retained I) → Option (FlexEvent (Retained I)),
          ParentForest p ∧ ∃ t, HornModel (Retained I) p t := by
  sorry

/-- Theorem 3. Number of candidate maps before filtering for rootedness. -/
theorem parent_map_count (k : ℕ) :
    Fintype.card (Fin (2 * k) → Option (Fin (2 * k))) = (2 * k + 1) ^ (2 * k) := by
  sorry

/-- Theorem 4. Exactly one Boolean per column when each column has at most one eligible zero. -/
theorem one_zero_iff (I : Instance S C) (valid : I.Valid)
    (sparse : ∀ c, (I.eligible c).card ≤ 1) :
    Feasible I ↔ ∃ z, ChoiceModel I (SparseLoss I) z := by
  sorry

/-- Theorem 4. For larger lists, enumerate only the exceptional columns of the retained instance. -/
theorem sparse_exceptions_iff (I : Instance S C) (valid : I.Valid) :
    Feasible I ↔ ∃ (L : {c // ¬ Unconflicted I c} → Finset S),
      (∀ c, Exceptional (Retained I) c → L c ⊆ (Retained I).eligible c) ∧
      (∀ c, ¬ Exceptional (Retained I) c → L c = ∅) ∧
      ∃ z, ChoiceModel (Retained I) (ConditionedLoss (Retained I) L) z := by
  sorry

/-- Theorem 4. Number of choices of membership at the exceptional eligible positions. -/
theorem optional_assignment_count (b : ℕ) :
    Fintype.card (Fin b → Bool) = 2 ^ b := by
  sorry

end ConstrainedCompletionChallenge
