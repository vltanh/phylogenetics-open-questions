module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace CertOrient

structure Backbone where
  vertices : Finset Nat
  arcs : Finset (Nat × Nat)
  root : Nat
  depth : Nat → ℝ

def Reaches (T : Backbone) := Relation.ReflTransGen (fun u v => (u, v) ∈ T.arcs)

structure Problem where
  tree : Backbone
  centroid : Nat
  left : Nat
  right : Nat
  anchors : Finset Nat
  radius : Nat → ℝ
  cost : Nat → ℝ

def Valid (P : Problem) : Prop :=
  let T := P.tree
  T.root ∈ T.vertices ∧ T.depth T.root = 0 ∧
  (∀ (u v : Nat), (u, v) ∈ T.arcs → u ∈ T.vertices ∧ v ∈ T.vertices ∧ T.depth u < T.depth v) ∧
  (∀ u, (u, T.root) ∉ T.arcs) ∧
  (∀ v ∈ T.vertices, v ≠ T.root → ∃! u, (u, v) ∈ T.arcs) ∧
  (∀ v ∈ T.vertices, Reaches T T.root v) ∧
  P.centroid ∈ T.vertices ∧ P.left ≠ P.right ∧
  (∀ u, (P.centroid, u) ∈ T.arcs ↔ u = P.left ∨ u = P.right) ∧
  ∀ a ∈ P.anchors, a ∈ T.vertices ∧ Reaches T P.centroid a ∧
    (∀ u, (a, u) ∉ T.arcs) ∧ 0 < P.radius a ∧ 0 < P.cost a

structure Point where
  child : Nat
  depth : ℝ

def Interior (P : Problem) (p : Point) : Prop :=
  ∃ u, (u, p.child) ∈ P.tree.arcs ∧ P.tree.depth u < p.depth ∧
    p.depth < P.tree.depth p.child

inductive Direction where
  | left
  | right
  | up
  deriving DecidableEq

noncomputable def direction (P : Problem) (p : Point) : Direction := by
  classical
  exact if Reaches P.tree P.left p.child then .left
  else if Reaches P.tree P.right p.child then .right else .up

noncomputable def score (P : Problem) (p : Point) (a : Nat) : ℝ := by
  classical
  exact if Reaches P.tree p.child a then p.depth else
    sSup {d | ∃ v ∈ P.tree.vertices, Reaches P.tree v a ∧
      Reaches P.tree v p.child ∧ P.tree.depth v = d}

def center (P : Problem) : ℝ := P.tree.depth P.centroid

noncomputable def certifies (P : Problem) (a : Nat) (y : ℝ) : Option Direction := by
  classical
  exact if center P < y - P.radius a then
    some (if Reaches P.tree P.left a then .left else .right)
  else if y + P.radius a < center P then some .up else none

def Region (P : Problem) (a : Nat) : Set Point :=
  {p | Interior P p ∧ center P + 2 * P.radius a < score P p a}

def MaximalGuard (P : Problem) (a : Nat) : Prop :=
  a ∈ P.anchors ∧ (Region P a).Nonempty ∧
  ∀ b ∈ P.anchors, Region P a ⊆ Region P b → Region P b ⊆ Region P a

abbrev Oracle := Nat → ℝ
abbrev Policy := List (Nat × ℝ) → Sum (Option Direction) Nat

def Allowed (P : Problem) (p : Point) (response : Oracle) : Prop :=
  ∀ a ∈ P.anchors, |response a - score P p a| ≤ P.radius a

def Neutral (P : Problem) : Oracle := fun a => center P + P.radius a

def ValidPolicy (P : Problem) (policy : Policy) : Prop :=
  ∀ history a, policy history = .inr a → a ∈ P.anchors

def run (policy : Policy) (response : Oracle) :
    Nat → List (Nat × ℝ) → Option Direction × List (Nat × ℝ)
  | 0, history =>
    match policy history with
    | .inl answer => (answer, history)
    | .inr _ => (none, history)
  | fuel + 1, history =>
    match policy history with
    | .inl answer => (answer, history)
    | .inr a => run policy response fuel (history ++ [(a, response a)])

def Sound (P : Problem) (policy : Policy) (budget : Nat) : Prop :=
  ∀ p, Interior P p → ∀ response, Allowed P p response → ∀ d,
    (run policy response budget []).1 = some d → d = direction P p

def CompleteDownward (P : Problem) (policy : Policy) (budget : Nat) : Prop :=
  ∀ p, (∃ a ∈ P.anchors, p ∈ Region P a) →
    ∀ response, Allowed P p response → (run policy response budget []).1.isSome

abbrev Targets := List (Point × ℝ)

def ValidTargets (P : Problem) (targets : Targets) : Prop :=
  ∀ target ∈ targets, Interior P target.1 ∧ direction P target.1 ≠ .up ∧ 0 ≤ target.2

noncomputable def PanelMass (P : Problem) (targets : Targets) (panel : Finset Nat) : ℝ := by
  classical
  exact (targets.map fun target =>
    if ∃ a ∈ panel, target.1 ∈ Region P a then target.2 else 0).sum

noncomputable def SuccessMass (policy : Policy) (budget : Nat) (targets : Targets)
    (rule : Point → Oracle) : ℝ :=
  (targets.map fun target =>
    if (run policy (rule target.1) budget []).1.isSome then target.2 else 0).sum

def AllowedRule (P : Problem) (rule : Point → Oracle) : Prop :=
  ∀ p, Interior P p → Allowed P p (rule p)

end CertOrient

namespace CertOrientChallenge

open CertOrient

theorem one_probe_sound (P : Problem) (hP : Valid P) (p : Point)
    (hp : Interior P p) (a : Nat) (ha : a ∈ P.anchors)
    (y : ℝ) (hy : |y - score P p a| ≤ P.radius a) (d : Direction) :
    certifies P a y = some d → d = direction P p := by
  sorry

theorem guard_regions_laminar (P : Problem) (hP : Valid P) :
    ∀ a ∈ P.anchors, ∀ b ∈ P.anchors,
      Region P a ⊆ Region P b ∨ Region P b ⊆ Region P a ∨
      Disjoint (Region P a) (Region P b) := by
  sorry

theorem neutral_trace_requires_each_maximal_guard (P : Problem) (hP : Valid P)
    (policy : Policy) (budget : Nat) (hValid : ValidPolicy P policy)
    (hSound : Sound P policy budget) (hComplete : CompleteDownward P policy budget) :
    ∀ a, MaximalGuard P a →
      ∃ reply ∈ (run policy (Neutral P) budget []).2, Region P reply.1 = Region P a := by
  sorry

theorem optimal_panel_uses_largest_maximal_regions (P : Problem) (hP : Valid P)
    (targets : Targets) (hTargets : ValidTargets P targets) (budget : Nat) :
    ∃ panel : Finset Nat, panel.card ≤ budget ∧
      (∀ a ∈ panel, MaximalGuard P a) ∧
      (∀ a ∈ panel, ∀ b ∈ panel, Region P a = Region P b → a = b) ∧
      ∀ other : Finset Nat, other ⊆ P.anchors → other.card ≤ budget →
        PanelMass P targets other ≤ PanelMass P targets panel := by
  sorry

theorem adaptive_policy_cannot_exceed_best_panel (P : Problem) (hP : Valid P)
    (targets : Targets) (hTargets : ValidTargets P targets)
    (policy : Policy) (budget : Nat) (hValid : ValidPolicy P policy)
    (hSound : Sound P policy budget) :
    ∃ panel : Finset Nat, panel ⊆ P.anchors ∧ panel.card ≤ budget ∧
      ∃ rule, AllowedRule P rule ∧
        SuccessMass policy budget targets rule ≤ PanelMass P targets panel := by
  sorry

end CertOrientChallenge
