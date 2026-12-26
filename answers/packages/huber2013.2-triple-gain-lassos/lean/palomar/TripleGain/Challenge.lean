-- Independent challenge: eight intentional target holes.
-- BEGIN SHARED DEFINITIONS
import Mathlib

/-! Definitions for the literal two-term observation theorem.  The forest is
    explicit input data: its steps are actual observations and its depth strictly
    decreases.  No injectivity, kernel description, or rank conclusion is assumed. -/

namespace TripleGain

structure System (V E : Type*) where
  lower : E → V
  upper : E → V
  factor : E → ℝ
  factor_ne_zero : ∀ e, factor e ≠ 0

variable {V E : Type*}

def System.eval (S : System V E) (h : V → ℝ) (e : E) : ℝ :=
  h (S.lower e) + S.factor e * h (S.upper e)

def System.Kernel (S : System V E) (h : V → ℝ) : Prop :=
  ∀ e, S.eval h e = 0

structure Forest (S : System V E) where
  root : V → V
  parent : V → V
  depth : V → ℕ
  scale : V → ℝ
  root_fixed : ∀ v, root (root v) = root v
  root_parent : ∀ v, root (parent v) = root v
  root_scale : ∀ v, scale (root v) = 1
  scale_ne_zero : ∀ v, scale v ≠ 0
  depth_parent : ∀ v, v ≠ root v → depth (parent v) < depth v
  parent_step : ∀ v, v ≠ root v → ∃ e,
    ((S.lower e = v ∧ S.upper e = parent v) ∨
     (S.lower e = parent v ∧ S.upper e = v)) ∧ S.eval scale e = 0
  edge_root : ∀ e, root (S.lower e) = root (S.upper e)

def Forest.residual {S : System V E} (F : Forest S) (e : E) : ℝ :=
  S.eval F.scale e

def Forest.lift {S : System V E} (F : Forest S) (t : V → ℝ) (v : V) : ℝ :=
  F.scale v * t (F.root v)

def Forest.RootAdmissible {S : System V E} (F : Forest S) (t : V → ℝ) : Prop :=
  ∀ e, F.residual e * t (F.root (S.lower e)) = 0

def Forest.Anchored {S : System V E} (F : Forest S) : Prop :=
  ∀ r, F.root r = r → ∃ e, F.root (S.lower e) = r ∧ F.residual e ≠ 0

def tripleEval (lower upper : ℝ) : ℝ := lower + 2 * upper

def baseEval (c : ℝ) (h : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![h 0 + c * h 3, h 2 + c * h 3,
    h 0 + c * h 2, h 1 + c * h 2]

def alternateEval (c : ℝ) (h : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![h 1 + c * h 3, h 2 + c * h 3,
    h 1 + c * h 2, h 1 + c * h 2]

def baseHeights : Fin 4 → ℝ := ![1, 1, 3, 4]
noncomputable def alternateHeights : Fin 4 → ℝ := ![1 / 2, 1, 3, 4]


variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

abbrev Cuts (X : Type*) := List (Finset X × ℝ)

def Hit (C A : Finset X) : Prop := (C ∩ A).Nonempty

def Crosses (C A : Finset X) : Prop := Hit C A ∧ ¬ A ⊆ C

open scoped Classical

noncomputable def cutValue : Cuts X → Finset X → ℝ
  | [], _ => 0
  | (C, w) :: es, A => (if Crosses C A then w else 0) + cutValue es A

noncomputable def rootedValue : Cuts X → Finset X → ℝ
  | [], _ => 0
  | (C, w) :: es, A => (if Hit C A then w else 0) + rootedValue es A

def selected (S : Finset X) (B : Finset Y) : Finset (Sum X Y) :=
  S.image Sum.inl ∪ B.image Sum.inr

def liftLeft (es : Cuts X) : Cuts (Sum X Y) :=
  es.map (fun e => (e.1.image Sum.inl, e.2))

def liftRight (es : Cuts Y) : Cuts (Sum X Y) :=
  es.map (fun e => (e.1.image Sum.inr, e.2))

def baseCuts (h : Fin 4 → ℝ) : Cuts (Fin 5) :=
  [({0}, h 3), ({1,2,3,4}, h 3-h 2),
   ({1,2}, h 2-h 0), ({3,4}, h 2-h 1),
   ({1}, h 0), ({2}, h 0), ({3}, h 1), ({4}, h 1)]

def alternateCuts (h : Fin 4 → ℝ) : Cuts (Fin 5) :=
  [({0}, h 3), ({1,2,3,4}, h 3-h 2),
   ({4}, h 2), ({1,2,3}, h 2-h 1),
   ({1}, h 1), ({2,3}, h 1-h 0), ({2}, h 0), ({3}, h 0)]

def observedTriple : Fin 4 → Finset (Fin 5) :=
  ![{0,1,2}, {0,2,4}, {1,2,4}, {1,3,4}]

def baseHierarchy : Finset (Finset (Fin 5)) :=
  {Finset.univ, {1,2,3,4}, {1,2}, {3,4}, {0}, {1}, {2}, {3}, {4}}

def alternateHierarchy : Finset (Finset (Fin 5)) :=
  {Finset.univ, {1,2,3,4}, {1,2,3}, {2,3}, {0}, {1}, {2}, {3}, {4}}

def hierarchyChildren (C : Finset (Finset (Fin 5))) (A : Finset (Fin 5)) :=
  C.filter (fun B => B ⊂ A ∧ ¬ ∃ D ∈ C, B ⊂ D ∧ D ⊂ A)

def BinaryHierarchy (C : Finset (Finset (Fin 5))) : Prop :=
  Finset.univ ∈ C ∧ (∀ x : Fin 5, {x} ∈ C) ∧
  (∀ A ∈ C, A.Nonempty) ∧
  (∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧
  (∀ A ∈ C, 1 < A.card → (hierarchyChildren C A).card = 2)

end TripleGain
-- END SHARED DEFINITIONS

namespace TripleGainChallenge

open TripleGain

variable {V E : Type*} {S : System V E}
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

theorem kernel_iff (F : Forest S) (z : V → ℝ) :
    S.Kernel z ↔
      (∀ v, z v = F.scale v * z (F.root v)) ∧ F.RootAdmissible z := by
  sorry

theorem injective_iff_anchored (F : Forest S) :
    Function.Injective S.eval ↔ F.Anchored := by
  sorry

theorem equal_observations_iff (F : Forest S) (h h₀ : V → ℝ) :
    S.eval h = S.eval h₀ ↔
      ∃ t : V → ℝ, F.RootAdmissible t ∧
        ∀ v, h v = h₀ v + F.scale v * t (F.root v) := by
  sorry

theorem literal_base_injective :
    Function.Injective (fun h : Fin 4 → ℝ =>
      fun i : Fin 4 => cutValue (baseCuts h) (observedTriple i)) := by
  sorry

theorem literal_counterexample :
    BinaryHierarchy baseHierarchy ∧ BinaryHierarchy alternateHierarchy ∧
    baseHierarchy ≠ alternateHierarchy ∧
    (∀ e ∈ baseCuts baseHeights, 0 < e.2) ∧
    (∀ e ∈ alternateCuts alternateHeights, 0 < e.2) ∧
    (∀ i : Fin 4, cutValue (baseCuts baseHeights) (observedTriple i) =
      cutValue (alternateCuts alternateHeights) (observedTriple i)) := by
  sorry

theorem anchor_padding [Fintype X] (es : Cuts X) (fs : Cuts Y)
    (S : Finset X) (B : Finset Y) (hS : S.Nonempty) (hB : B.Nonempty)
    (H r : ℝ) :
    cutValue (liftLeft es ++ liftRight fs ++
      [(Finset.univ.image Sum.inl, H-r)]) (selected S B) =
      rootedValue es S + rootedValue fs B + H-r := by
  sorry

theorem padded_counterexample (fs : Cuts Y) (B : Finset Y) (hB : B.Nonempty)
    (H : ℝ) (i : Fin 4) :
    cutValue (liftLeft (baseCuts baseHeights) ++ liftRight fs ++
      [(Finset.univ.image Sum.inl, H-baseHeights 3)])
      (selected (observedTriple i) B) =
    cutValue (liftLeft (alternateCuts alternateHeights) ++ liftRight fs ++
      [(Finset.univ.image Sum.inl, H-alternateHeights 3)])
      (selected (observedTriple i) B) := by
  sorry

theorem padded_calibrated_injective {C D : Type*} (calibrate : C → D)
    (hcal : Function.Injective calibrate) (rootHeight : C → ℝ)
    (anchorCuts : C → Cuts Y) (B : Finset Y) (hB : B.Nonempty) :
    Function.Injective (fun x : C × (Fin 4 → ℝ) =>
      (calibrate x.1, fun i : Fin 4 =>
        cutValue (liftLeft (baseCuts x.2) ++ liftRight (anchorCuts x.1) ++
          [(Finset.univ.image Sum.inl, rootHeight x.1-x.2 3)])
          (selected (observedTriple i) B))) := by
  sorry

end TripleGainChallenge
