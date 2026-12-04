import Mathlib

namespace GhostSurvival

noncomputable section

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

end
end GhostSurvival

namespace GhostSurvival

noncomputable section

theorem native_determinant_vanishes {X : Type} (M : PureRoot X) (p q : Pair X)
    (s t : ℝ) (hs : M.root ≤ s) (ht : M.root ≤ t) :
    crossProduct M.native p q s t = 0 := by
  sorry

theorem onset_preserved {X : Type} [DecidableEq X] (G : GhostModel X)
    (p : Pair X) (t : ℝ) :
    observedSurvival G p t < 1 ↔ G.base.onset p < t := by
  sorry

theorem ghost_determinant {X : Type} [DecidableEq X] (G : GhostModel X)
    (p q : Pair X) (hp : G.recipient ∉ p.1) (hq : G.recipient ∈ q.1)
    (s t : ℝ) (hs : G.base.root ≤ s) (hst : s < t) (ht : t ≤ G.donorAge) :
    crossProduct (observedSurvival G) p q s t =
      G.base.native p G.base.root * G.inheritance *
        (G.base.ancestral s - G.base.ancestral t) ∧
    0 < crossProduct (observedSurvival G) p q s t := by
  sorry

theorem recipient_by_conditional_survival {X : Type} [DecidableEq X] (G : GhostModel X)
    (p : Pair X) (t : ℝ) (ht : G.base.root < t) (unadmixed : ∃ q : Pair X, G.recipient ∉ q.1) :
    (G.recipient ∈ p.1 ↔
      ∃ q, rootNormalized (observedSurvival G) G.base.root q t <
        rootNormalized (observedSurvival G) G.base.root p t) ∧
    (∃ q, rootNormalized (observedSurvival G) G.base.root q t = G.base.ancestral t) ∧
    ∀ q, G.base.ancestral t ≤ rootNormalized (observedSurvival G) G.base.root q t := by
  sorry

theorem donor_age_ratio_plateau {X : Type} [DecidableEq X] (G : GhostModel X)
    (q : Pair X) (hq : G.recipient ∈ q.1) (rootPair : G.base.onset q = G.base.root) :
    StrictMonoOn (profileRatio G q) (Set.Icc G.base.root G.donorAge) ∧
      ∀ t ≥ G.donorAge, profileRatio G q t = profileRatio G q G.donorAge := by
  sorry

theorem inheritance_from_pre_donor_survival {X : Type} [DecidableEq X] (G : GhostModel X)
    (q : Pair X) (hq : G.recipient ∈ q.1) (rootPair : G.base.onset q = G.base.root)
    (t : ℝ) (ht : G.base.root < t) (hghost : t ≤ G.donorAge) :
    (observedSurvival G q t - G.base.ancestral t) / (1 - G.base.ancestral t) =
      G.inheritance := by
  sorry

theorem calibrated_empirical_survival {X : Type} {m : ℕ}
    (dates reported : Pair X → Fin m → ℝ) (truth : Pair X → ℝ → ℝ) (hm : 0 < m)
    (delta cap h : ℝ) (u : ℕ) (nonnegative : 0 ≤ h)
    (bound : ∀ p, outlierCount dates reported h p ≤ u)
    (lip : ∀ p s t, |truth p s - truth p t| ≤ cap * |s - t|)
    (empirical : ∀ p t, |dateSurvival dates p t - truth p t| ≤ delta) :
    ∀ p t, |dateSurvival reported p t - truth p t| ≤ errorAllowance delta cap h u m := by
  sorry

theorem postroot_order_statistic {X : Type} {m : ℕ}
    (reported dates : Pair X → Fin m → ℝ) (p : Pair X)
    (root cutoff error : ℝ) (u : ℕ)
    (rank : RankDate (reported p) u cutoff)
    (calibrated : outlierCount dates reported error p ≤ u)
    (onset : ∀ i, root ≤ dates p i) :
    root ≤ cutoff + error := by
  sorry

theorem determinant_with_estimation_error {X : Type}
    (truth estimate : Pair X → ℝ → ℝ) (e : ℝ) (p q : Pair X) (s t : ℝ)
    (truthRange : boundedSurvival truth) (estimateRange : boundedSurvival estimate)
    (uniformError : ∀ r v, |estimate r v - truth r v| ≤ e) :
    |crossProduct estimate p q s t - crossProduct truth p q s t| ≤ 4 * e := by
  sorry

end
end GhostSurvival
