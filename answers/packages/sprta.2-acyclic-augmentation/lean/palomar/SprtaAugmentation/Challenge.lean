import Mathlib

/-!
Definitions for the exact fixed-port compatibility problem motivated by SPRTA.
`Walk` permits length zero. `Acyclic R` excludes an edge followed by a walk back,
so it excludes precisely nonempty closed directed walks. No ranking assumption
or assumed graph correspondence is used.
-/

namespace SprtaAugmentation

universe u v

inductive Walk {V : Type u} (R : V → V → Prop) : V → V → Prop
  | nil (x : V) : Walk R x x
  | cons {x y z : V} : R x y → Walk R y z → Walk R x z

def Acyclic {V : Type u} (R : V → V → Prop) : Prop :=
  ∀ ⦃x y : V⦄, R x y → ¬ Walk R y x

def Proposal {V : Type u} {E : Type v} (chosen : E → Prop)
    (tail head : E → V) (x y : V) : Prop :=
  ∃ e, chosen e ∧ x = tail e ∧ y = head e

def Augmented {V : Type u} {E : Type v} (base : V → V → Prop)
    (chosen : E → Prop) (tail head : E → V) (x y : V) : Prop :=
  base x y ∨ Proposal chosen tail head x y

def Interaction {V : Type u} {E : Type v} (base : V → V → Prop)
    (chosen : E → Prop) (tail head : E → V) (e f : E) : Prop :=
  chosen e ∧ chosen f ∧ Walk base (head e) (tail f)

/-- A finite chain, represented in the ambient type `I × ℕ`.
    All its edges have positions in `0,...,bound`. Vertices beyond `bound`
    are isolated and do not affect acyclicity. -/
def Chain {I : Type u} (bound : ℕ) (x y : I × ℕ) : Prop :=
  x.1 = y.1 ∧ y.2 = x.2 + 1 ∧ y.2 ≤ bound

def portTail {I : Type u} {m : ℕ} (source : Fin m → I)
    (e : Fin m) : I × ℕ := (source e, m + 1 + e.val)

def portHead {I : Type u} {m : ℕ} (target : Fin m → I)
    (e : Fin m) : I × ℕ := (target e, e.val)

def LineGraph {I : Type u} {E : Type v} (chosen : E → Prop)
    (source target : E → I) (e f : E) : Prop :=
  chosen e ∧ chosen f ∧ target e = source f

def retainedWeight {m : ℕ} (w : Fin m → ℚ) (F : Finset (Fin m)) : ℚ :=
  ∑ e ∈ F, w e

end SprtaAugmentation

namespace SprtaAugmentationChallenge

open SprtaAugmentation

theorem interaction_criterion {V : Type*} {E : Type*}
    (base : V → V → Prop) (chosen : E → Prop) (tail head : E → V)
    (hb : Acyclic base) :
    Acyclic (Augmented base chosen tail head) ↔
      Acyclic (Interaction base chosen tail head) := by
  sorry

theorem port_reduction {I : Type*} {m : ℕ}
    (source target : Fin m → I) (chosen : Fin m → Prop) :
    Acyclic (Augmented (Chain (2 * m)) chosen (portTail source) (portHead target)) ↔
      Acyclic (Proposal chosen source target) := by
  sorry

theorem weighted_threshold_reduction {I : Type*} {m : ℕ}
    (source target : Fin m → I) (available : Finset (Fin m))
    (w : Fin m → ℚ) (threshold : ℚ) :
    (∃ F : Finset (Fin m), F ⊆ available ∧
      Acyclic (Augmented (Chain (2 * m)) (fun e => e ∈ F)
        (portTail source) (portHead target)) ∧ threshold ≤ retainedWeight w F) ↔
    (∃ F : Finset (Fin m), F ⊆ available ∧
      Acyclic (Proposal (fun e => e ∈ F) source target) ∧
        threshold ≤ retainedWeight w F) := by
  sorry

theorem free_pendant_ports_acyclic {I : Type*} {m : ℕ}
    (source target : Fin m → I) (chosen : Fin m → Prop) :
    Acyclic (Augmented (Chain (2 * m)) chosen (portHead source) (portTail target)) := by
  sorry

end SprtaAugmentationChallenge
