module
public import Mathlib
@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace CherryUncertainty

open scoped BigOperators

inductive Shape where
  | tip
  | fork (left right : Shape)
  deriving DecidableEq, Repr

def Shape.leaves : Shape → ℕ
  | .tip => 1
  | .fork l r => l.leaves + r.leaves

def Shape.isTip : Shape → Bool
  | .tip => true
  | .fork _ _ => false

def Shape.cherries : Shape → ℕ
  | .tip => 0
  | .fork l r => l.cherries + r.cherries + if l.isTip && r.isTip then 1 else 0

inductive Macro where
  | single
  | block
  | fork (left right : Macro)
  deriving DecidableEq, Repr

def Macro.singles : Macro → ℕ
  | .single => 1
  | .block => 0
  | .fork l r => l.singles + r.singles

def Macro.blocks : Macro → ℕ
  | .single => 0
  | .block => 1
  | .fork l r => l.blocks + r.blocks

def Macro.isSingle : Macro → Bool
  | .single => true
  | _ => false

def Macro.cherries : Macro → ℕ
  | .single => 0
  | .block => 0
  | .fork l r => l.cherries + r.cherries + if l.isSingle && r.isSingle then 1 else 0

def Admissible (s t a : ℕ) : Prop := 2 * a ≤ s ∧ (t = 0 → 1 ≤ a)

instance (s t a : ℕ) : Decidable (Admissible s t a) :=
  inferInstanceAs (Decidable (2 * a ≤ s ∧ (t = 0 → 1 ≤ a)))

/-- Replace every macro single by a leaf and every block by a nonleaf binary tree.
The last argument counts cherries already inside the block replacements. -/
inductive Expansion : Macro → Shape → ℕ → Prop where
  | single : Expansion .single .tip 0
  | block (tree : Shape) (h : tree.isTip = false) :
      Expansion .block tree tree.cherries
  | fork {l r : Macro} {x y : Shape} {a b : ℕ} :
      Expansion l x a → Expansion r y b →
      Expansion (.fork l r) (.fork x y) (a + b)

structure Profile where
  singles : ℕ
  blocks : ℕ
  fixed : ℕ
  cost : ℕ
  deriving DecidableEq, Repr

def leafProfile : Profile := ⟨1, 0, 0, 0⟩
def merge (x y : Profile) : Profile :=
  ⟨x.singles + y.singles, x.blocks + y.blocks,
   x.fixed + y.fixed, x.cost + y.cost⟩
def contract (x : Profile) : Profile :=
  ⟨x.singles, x.blocks, x.fixed, x.cost + 1⟩
def close (x : Profile) (a : ℕ) : Profile := ⟨0, 1, x.fixed + a, x.cost⟩
def Closed (x : Profile) : Prop := x.singles = 0 ∧ x.blocks = 1

instance (x : Profile) : Decidable (Closed x) :=
  inferInstanceAs (Decidable (x.singles = 0 ∧ x.blocks = 1))

/-- An open frontier produced by contractions and actual local binary refinements.
Keeping a node costs nothing; removing its incoming clade costs one. -/
inductive Certificate : Shape → Profile → Prop where
  | tip : Certificate .tip leafProfile
  | cut {l r : Shape} {x y : Profile} :
      Certificate l x → Certificate r y →
      Certificate (.fork l r) (contract (merge x y))
  | keep {l r : Shape} {x y : Profile} (m : Macro) :
      Certificate l x → Certificate r y →
      m.singles = x.singles + y.singles →
      m.blocks = x.blocks + y.blocks →
      Certificate (.fork l r) (close (merge x y) m.cherries)

/-- A complete refinement; the root is retained and never charged. -/
inductive Complete : Shape → ℕ → ℕ → Prop where
  | tip : Complete .tip 0 0
  | fork {l r : Shape} {x y : Profile} (m : Macro) :
      Certificate l x → Certificate r y →
      m.singles = x.singles + y.singles →
      m.blocks = x.blocks + y.blocks →
      Complete (.fork l r) (x.fixed + y.fixed + m.cherries) (x.cost + y.cost)

def choices (s t : ℕ) : Finset ℕ :=
  (Finset.range (s + 1)).filter (fun a => Admissible s t a)

def step (x y : Profile) : Finset Profile :=
  insert (contract (merge x y))
    ((choices (x.singles + y.singles) (x.blocks + y.blocks)).image
      (fun a => close (merge x y) a))

def states (k : ℕ) : Shape → Finset Profile
  | .tip => {leafProfile}
  | .fork l r =>
      ((states k l).biUnion (fun x => (states k r).biUnion (fun y => step x y))).filter
        (fun q => q.cost ≤ k)

def possible (k : ℕ) : Shape → Finset ℕ
  | .tip => {0}
  | .fork l r =>
      ((states k (.fork l r)).filter Closed).image Profile.fixed

noncomputable def eventMass {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (event : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if event ω then w ω else 0

def robustReject {Ω : Type*} (candidate : Ω → Finset ℕ) (reject : ℕ → Prop)
    (ω : Ω) : Prop := ∀ c ∈ candidate ω, reject c

end CherryUncertainty
-- END SHARED DEFINITIONS

namespace CherryUncertaintyChallenge
open CherryUncertainty

theorem refinement_iff (s t a : ℕ) (hsize : 2 ≤ s + t) :
    (∃ m : Macro, m.singles = s ∧ m.blocks = t ∧ m.cherries = a) ↔
      Admissible s t a := by
  sorry

theorem expansion_cherries {m : Macro} {t : Shape} {a : ℕ} (h : Expansion m t a) :
    t.cherries = m.cherries + a := by
  sorry

theorem states_iff (k : ℕ) (t : Shape) (q : Profile) :
    q ∈ states k t ↔ Certificate t q ∧ q.cost ≤ k := by
  sorry

theorem possible_iff (k : ℕ) (t : Shape) (c : ℕ) :
    c ∈ possible k t ↔ ∃ d, d ≤ k ∧ Complete t c d := by
  sorry

theorem state_bounds {k : ℕ} {t : Shape} {q : Profile} (h : q ∈ states k t) :
    q.cost ≤ k ∧ 1 ≤ q.singles + q.blocks ∧
      q.singles + q.blocks ≤ q.cost + 1 ∧ q.singles + q.blocks ≤ k + 1 ∧
      2 * q.fixed + q.singles ≤ t.leaves := by
  sorry

theorem robust_event_bound {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (truth : Ω → ℕ) (candidate : Ω → Finset ℕ)
    (reject : ℕ → Prop) :
    eventMass w (robustReject candidate reject) ≤
      eventMass w (fun ω => reject (truth ω)) +
      eventMass w (fun ω => truth ω ∉ candidate ω) := by
  sorry

theorem robust_level {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (truth : Ω → ℕ) (candidate : Ω → Finset ℕ)
    (reject : ℕ → Prop) (alpha delta : ℝ)
    (base : eventMass w (fun ω => reject (truth ω)) ≤ alpha)
    (coverage : eventMass w (fun ω => truth ω ∉ candidate ω) ≤ delta) :
    eventMass w (robustReject candidate reject) ≤ alpha + delta := by
  sorry

theorem robust_level_reserved {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (truth : Ω → ℕ) (candidate : Ω → Finset ℕ)
    (reject : ℕ → Prop) (alpha delta : ℝ)
    (base : eventMass w (fun ω => reject (truth ω)) ≤ alpha - delta)
    (coverage : eventMass w (fun ω => truth ω ∉ candidate ω) ≤ delta) :
    eventMass w (robustReject candidate reject) ≤ alpha := by
  sorry

end CherryUncertaintyChallenge
