module
public import Mathlib

@[expose] public noncomputable section
namespace GhostSurvival

abbrev Pair (X : Type) := {p : Finset X // p.card = 2}

structure PureRoot (X : Type) where
  root : ℝ
  onset : Pair X → ℝ
  native : Pair X → ℝ → ℝ
  ancestral : ℝ → ℝ
  onset_le : ∀ p, onset p ≤ root
  native_range : ∀ p t, 0 < native p t ∧ native p t ≤ 1
  native_onset : ∀ p t, native p t < 1 ↔ onset p < t
  ancestral_at_root : ancestral root = 1
  ancestral_positive : ∀ t ≥ root, 0 < ancestral t
  ancestral_decreases : StrictAntiOn ancestral (Set.Ici root)
  factors : ∀ p t, root ≤ t → native p t = native p root * ancestral t

structure GhostModel (X : Type) where
  base : PureRoot X
  recipient : X
  donorAge : ℝ
  inheritance : ℝ
  donor_old : base.root < donorAge
  inheritance_pos : 0 < inheritance
  inheritance_lt : inheritance < 1

def ghostRoute {X : Type} (G : GhostModel X) (t : ℝ) : ℝ :=
  if t ≤ G.donorAge then 1 else G.base.ancestral t / G.base.ancestral G.donorAge

def observedSurvival {X : Type} [DecidableEq X] (G : GhostModel X) (p : Pair X) (t : ℝ) : ℝ :=
  if G.recipient ∈ p.1 then (1 - G.inheritance) * G.base.native p t + G.inheritance * ghostRoute G t
  else G.base.native p t

def rootNormalized {X : Type} (w : Pair X → ℝ → ℝ) (b : ℝ) (p : Pair X) (t : ℝ) : ℝ :=
  w p t / w p b

def crossProduct {X : Type} (w : Pair X → ℝ → ℝ) (p q : Pair X) (s t : ℝ) : ℝ :=
  w p s * w q t - w p t * w q s

def profileRatio {X : Type} [DecidableEq X] (G : GhostModel X) (p : Pair X) (t : ℝ) : ℝ :=
  observedSurvival G p t / G.base.ancestral t

def dateSurvival {X : Type} {m : ℕ} (times : Pair X → Fin m → ℝ) (p : Pair X) (t : ℝ) : ℝ :=
  ((Finset.univ.filter fun i => t < times p i).card : ℝ) / (m : ℝ)

def outlierCount {X : Type} {m : ℕ} (trueDates reported : Pair X → Fin m → ℝ)
    (h : ℝ) (p : Pair X) : ℕ :=
  (Finset.univ.filter fun i => h < |reported p i - trueDates p i|).card

def RankDate {m : ℕ} (dates : Fin m → ℝ) (u : ℕ) (t : ℝ) : Prop :=
  (Finset.univ.filter fun i => dates i < t).card ≤ u ∧
    u + 1 ≤ (Finset.univ.filter fun i => dates i ≤ t).card

def boundedSurvival {X : Type} (w : Pair X → ℝ → ℝ) : Prop :=
  ∀ p t, w p t ∈ Set.Icc (0 : ℝ) 1

def errorAllowance (delta cap h : ℝ) (u m : ℕ) : ℝ :=
  delta + cap * h + (u : ℝ) / (m : ℝ)

end GhostSurvival
