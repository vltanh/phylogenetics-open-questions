import StickyStar.Population

/-! Finite-coordinate definitions; diagonal entries never enter the norm. -/
namespace StickyStarChallenge

abbrev Array (X : Type*) := X → X → ℝ
abbrev Edge (X : Type*) := {p : X × X // p.1 ≠ p.2}

instance edgeNonempty {X : Type*} [Nontrivial X] : Nonempty (Edge X) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact ⟨⟨(a,b), hab⟩⟩

def Symmetric {X : Type*} (v : Array X) : Prop := ∀ a b, v a b = v b a

def Ultrametric {X : Type*} (v : Array X) : Prop :=
  Symmetric v ∧ ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    v a b ≤ max (v a c) (v b c)

noncomputable def fmax {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

noncomputable def fmin {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty f

noncomputable def oscillation {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (v : Array X) : ℝ :=
  fmax (fun e : Edge X => v e.1.1 e.1.2) -
    fmin (fun e : Edge X => v e.1.1 e.1.2)

noncomputable def distance {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (v u : Array X) : ℝ := oscillation (fun a b => v a b - u a b)

def Active {X : Type*} (r a b : X) : Prop := r ≠ a ∧ r ≠ b ∧ a ≠ b

noncomputable def tripleSum {X : Type*} [Fintype X] (f : X → X → X → ℝ) : ℝ := by
  classical
  exact ∑ r, ∑ a, ∑ b, if Active r a b then f r a b else 0

instance incidentNonempty {X : Type*} [Nontrivial X] (r : X) :
    Nonempty {x : X // x ≠ r} := by
  obtain ⟨x, hx⟩ := exists_ne r
  exact ⟨⟨x, hx⟩⟩

noncomputable def rootMin {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (v : Array X) (r : X) : ℝ := fmin (fun x : {x : X // x ≠ r} => v r x.1)

def triOsc (x y z : ℝ) : ℝ := max x (max y z) - min x (min y z)

noncomputable def triangleSum {X : Type*} [Fintype X] (v : Array X) : ℝ :=
  tripleSum (fun r a b => triOsc (v r a) (v r b) (v a b))

noncomputable def supportSum {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (v : Array X) : ℝ := tripleSum (fun r a b => v a b - rootMin v r)

abbrev Family (X : Type*) := X → X → X → Array X
abbrev ScalarFamily (X : Type*) := X → X → X → ℝ

/-- Each active sample has its minimum on the designated cherry and its maximum
on every pair incident to the designated outgroup. -/
structure Extremes {X : Type*} (U : Family X) (low high : ScalarFamily X) : Prop where
  lower : ∀ r a b, Active r a b → ∀ x y, x ≠ y → low r a b ≤ U r a b x y
  upper : ∀ r a b, Active r a b → ∀ x y, x ≠ y → U r a b x y ≤ high r a b
  cherry : ∀ r a b, Active r a b → U r a b a b = low r a b
  root : ∀ r a b, Active r a b → ∀ x, x ≠ r → U r a b r x = high r a b

noncomputable def objective {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (U : Family X) (w : ScalarFamily X) (v : Array X) : ℝ :=
  tripleSum (fun r a b => w r a b * (distance v (U r a b))^2)

noncomputable def coefficientError {X : Type*} [Fintype X]
    (w low high : ScalarFamily X) : ℝ :=
  tripleSum (fun r a b => |2 * w r a b * (high r a b - low r a b) - 2|)

/-- An ordered triple of distinct labels. -/
abbrev Frame (X : Type*) := Fin 3 ↪ X

def frameAction {X : Type*} (σ : Equiv.Perm X) (t : Frame X) : Frame X :=
  t.trans σ.toEmbedding

/-- Label permutations act on off-diagonal coordinates; diagonals remain
irrelevant to every distance and objective in this development. -/
def relabel {X : Type*} (σ : Equiv.Perm X) (u : Array X) : Array X :=
  fun a b => u (σ.symm a) (σ.symm b)

def localSupport {X : Type*} (v : Array X) (r a b : X) : ℝ :=
  v a b - min (v r a) (v r b)

noncomputable def orbitObjective {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (u v : Array X) : ℝ :=
  (∑ σ : Equiv.Perm X, (distance v (relabel σ u))^2) /
    (Fintype.card (Equiv.Perm X) : ℝ)

/-- Exchangeability is the actual measure-preservation of every coordinate
relabeling, not an assumed identity of averaged objectives. -/
def Exchangeable {X : Type*} (μ : MeasureTheory.Measure (Array X)) : Prop :=
  ∀ σ : Equiv.Perm X, MeasureTheory.MeasurePreserving (relabel σ) μ μ

noncomputable def populationObjective {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (μ : MeasureTheory.Measure (Array X)) (v : Array X) : ℝ :=
  ∫ u, (distance v u)^2 ∂μ

noncomputable def meanRange {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (μ : MeasureTheory.Measure (Array X)) : ℝ := ∫ u, oscillation u ∂μ


noncomputable def combHeight {n : ℕ} (r a b x : Fin n) : ℝ :=
  if x = r then 2 else if x = a ∨ x = b then 1
  else 1 + ((x.val : ℝ)+1)/((n : ℝ)+1)

noncomputable def combFamily (n : ℕ) : Family (Fin n) :=
  fun r a b x y => max (combHeight r a b x) (combHeight r a b y)


open MeasureTheory Finset

variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]

theorem oscillation_zero_iff (v : Array X) :
    oscillation v = 0 ↔ ∃ c : ℝ, ∀ a b, a ≠ b → v a b = c := by
  exact StickyStar.oscillation_zero_iff v

theorem triangles_le_support (v : Array X) (hs : Symmetric v) :
    triangleSum v ≤ 3 * supportSum v := by
  exact StickyStar.triangles_le_support v hs

theorem oscillation_le_triangles (v : Array X) (hs : Symmetric v) :
    oscillation v ≤ 2 * triangleSum v := by
  exact StickyStar.oscillation_le_triangles v hs

theorem support_coercive (v : Array X) (hs : Symmetric v) :
    oscillation v / 6 ≤ supportSum v := by
  exact StickyStar.support_coercive v hs

theorem baseline_distance (U : Family X) (low high : ScalarFamily X)
    (hU : Extremes U low high) {r a b : X} (h : Active r a b) :
    distance (fun _ _ => 0) (U r a b) = high r a b-low r a b := by
  have hU' : StickyStar.Extremes U low high :=
    ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩
  exact StickyStar.baseline_distance U low high hU' h

theorem distance_support (U : Family X) (low high : ScalarFamily X)
    (hU : Extremes U low high) (v : Array X)
    {r a b : X} (h : Active r a b) :
    high r a b-low r a b + (v a b-rootMin v r) ≤ distance v (U r a b) := by
  have hU' : StickyStar.Extremes U low high :=
    ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩
  exact StickyStar.distance_support U low high hU' v h

theorem individual_gap (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (v : Array X) {r a b : X}
    (h : Active r a b) (hw : 0 ≤ w r a b) :
    2*w r a b*(high r a b-low r a b)*(v a b-rootMin v r) ≤
      w r a b*(distance v (U r a b))^2-
      w r a b*(distance (fun _ _ => 0) (U r a b))^2 := by
  have hU' : StickyStar.Extremes U low high :=
    ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩
  exact StickyStar.individual_gap U low high w hU' v h hw

theorem robust_gap (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (hw : ∀ r a b, Active r a b → 0 ≤ w r a b)
    (v : Array X) (hs : Symmetric v) :
    objective U w (fun _ _ => 0) +
      (1/3-coefficientError w low high)*oscillation v ≤ objective U w v := by
  have hU' : StickyStar.Extremes U low high :=
    ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩
  exact StickyStar.robust_gap U low high w hU' hw v hs

theorem unique_star (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (hw : ∀ r a b, Active r a b → 0 ≤ w r a b)
    (herr : coefficientError w low high < 1/3)
    (v : Array X) (hs : Symmetric v)
    (hbest : objective U w v ≤ objective U w (fun _ _ => 0)) :
    ∃ c : ℝ, ∀ a b, a ≠ b → v a b = c := by
  have hU' : StickyStar.Extremes U low high :=
    ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩
  exact StickyStar.unique_star U low high w hU' hw herr v hs hbest

theorem approximate_mean_error (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (hw : ∀ r a b, Active r a b → 0 ≤ w r a b)
    (herr : coefficientError w low high < 1/3)
    (v : Array X) (hs : Symmetric v) (ε : ℝ)
    (hnear : objective U w v ≤ objective U w (fun _ _ => 0)+ε) :
    oscillation v ≤ ε/(1/3-coefficientError w low high) := by
  have hU' : StickyStar.Extremes U low high :=
    ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩
  exact StickyStar.approximate_mean_error U low high w hU' hw herr v hs ε hnear

theorem comb_height_root {n : ℕ} (r a b : Fin n) : combHeight r a b r = 2 := by
  exact StickyStar.comb_height_root r a b

theorem comb_height_cherry {n : ℕ} {r a b : Fin n} (h : Active r a b) :
    combHeight r a b a = 1 ∧ combHeight r a b b = 1 := by
  exact StickyStar.comb_height_cherry h

theorem comb_height_interior {n : ℕ} (r a b x : Fin n)
    (hxr : x ≠ r) (hxa : x ≠ a) (hxb : x ≠ b) :
    1 < combHeight r a b x ∧ combHeight r a b x < 2 := by
  exact StickyStar.comb_height_interior r a b x hxr hxa hxb

theorem comb_height_injective {n : ℕ} (r a b x y : Fin n)
    (hxr : x ≠ r) (hxa : x ≠ a) (hxb : x ≠ b)
    (hyr : y ≠ r) (hya : y ≠ a) (hyb : y ≠ b)
    (heq : combHeight r a b x = combHeight r a b y) : x = y := by
  exact StickyStar.comb_height_injective r a b x y hxr hxa hxb hyr hya hyb heq

theorem comb_ultrametric (n : ℕ) (r a b : Fin n) :
    Ultrametric (combFamily n r a b) := by
  exact StickyStar.comb_ultrametric n r a b

theorem comb_extremes (n : ℕ) :
    Extremes (combFamily n) (fun _ _ _ => 1) (fun _ _ _ => 2) := by
  have hU := StickyStar.comb_extremes n
  exact ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩

theorem explicit_gap (n : ℕ) [Nontrivial (Fin n)] (v : Array (Fin n))
    (hs : Symmetric v) :
    objective (combFamily n) (fun _ _ _ => 1) (fun _ _ => 0) + oscillation v/3 ≤
      objective (combFamily n) (fun _ _ _ => 1) v := by
  exact StickyStar.explicit_gap n v hs

theorem explicit_unique_star (n : ℕ) [Nontrivial (Fin n)] (v : Array (Fin n))
    (hs : Symmetric v)
    (hbest : objective (combFamily n) (fun _ _ _ => 1) v ≤
      objective (combFamily n) (fun _ _ _ => 1) (fun _ _ => 0)) :
    ∃ c : ℝ, ∀ a b, a ≠ b → v a b = c := by
  exact StickyStar.explicit_unique_star n v hs hbest

theorem frame_card : Fintype.card (Frame X) =
    Fintype.card X * (Fintype.card X - 1) * (Fintype.card X - 2) := by
  exact StickyStar.frame_card 

theorem frame_action_transitive (s t : Frame X) :
    ∃ σ : Equiv.Perm X, frameAction σ s = t := by
  exact StickyStar.frame_action_transitive s t

theorem frame_orbit_count (f : Frame X → ℝ) (t₀ : Frame X) :
    (Fintype.card (Frame X) : ℝ) *
        (∑ σ : Equiv.Perm X, f (frameAction σ t₀)) =
      (Fintype.card (Equiv.Perm X) : ℝ) * (∑ t : Frame X, f t) := by
  exact StickyStar.frame_orbit_count f t₀

theorem local_support_sum (v : Array X) (hs : Symmetric v) :
    3 * tripleSum (localSupport v) = triangleSum v := by
  exact StickyStar.local_support_sum v hs

theorem frame_orbit_support [Nonempty (Frame X)] (v : Array X) (hs : Symmetric v)
    (t₀ : Frame X) :
    (∑ σ : Equiv.Perm X,
        localSupport v ((frameAction σ t₀) 0) ((frameAction σ t₀) 1)
          ((frameAction σ t₀) 2)) / (Fintype.card (Equiv.Perm X) : ℝ) =
      triangleSum v / (3 * (Fintype.card (Frame X) : ℝ)) := by
  exact StickyStar.frame_orbit_support v hs t₀

theorem ultrametric_max_neighbor (u : Array X) (hu : Ultrametric u) (a : X) :
    ∃ r, a ≠ r ∧ u a r = fmax (fun e : Edge X => u e.1.1 e.1.2) := by
  exact StickyStar.ultrametric_max_neighbor u hu a

theorem ultrametric_extreme_frame (u : Array X) (hu : Ultrametric u)
    (hR : 0 < oscillation u) :
    ∃ t : Frame X,
      u (t 1) (t 2) = fmin (fun e : Edge X => u e.1.1 e.1.2) ∧
      u (t 0) (t 1) = fmax (fun e : Edge X => u e.1.1 e.1.2) ∧
      u (t 0) (t 2) = fmax (fun e : Edge X => u e.1.1 e.1.2) := by
  exact StickyStar.ultrametric_extreme_frame u hu hR

theorem extreme_frame_distance (u v : Array X) (t : Frame X)
    (hlo : u (t 1) (t 2) = fmin (fun e : Edge X => u e.1.1 e.1.2))
    (hhi₁ : u (t 0) (t 1) = fmax (fun e : Edge X => u e.1.1 e.1.2))
    (hhi₂ : u (t 0) (t 2) = fmax (fun e : Edge X => u e.1.1 e.1.2)) :
    oscillation u + localSupport v (t 0) (t 1) (t 2) ≤ distance v u := by
  exact StickyStar.extreme_frame_distance u v t hlo hhi₁ hhi₂

theorem relabeled_extreme_square (u v : Array X) (t : Frame X)
    (hlo : u (t 1) (t 2) = fmin (fun e : Edge X => u e.1.1 e.1.2))
    (hhi₁ : u (t 0) (t 1) = fmax (fun e : Edge X => u e.1.1 e.1.2))
    (hhi₂ : u (t 0) (t 2) = fmax (fun e : Edge X => u e.1.1 e.1.2))
    (σ : Equiv.Perm X) :
    (oscillation u)^2 + 2 * oscillation u *
      localSupport v ((frameAction σ t) 0) ((frameAction σ t) 1)
        ((frameAction σ t) 2) ≤ (distance v (relabel σ u))^2 := by
  exact StickyStar.relabeled_extreme_square u v t hlo hhi₁ hhi₂ σ

theorem orbit_gap [Nonempty (Frame X)] (u v : Array X)
    (hu : Ultrametric u) (hv : Symmetric v) :
    (oscillation u)^2 + oscillation u /
      (3 * (Fintype.card (Frame X) : ℝ)) * oscillation v ≤ orbitObjective u v := by
  exact StickyStar.orbit_gap u v hu hv

theorem distance_from_star (u : Array X) :
    distance (fun _ _ => 0) u = oscillation u := by
  exact StickyStar.distance_from_star u

theorem range_integrable (μ : Measure (Array X)) [IsFiniteMeasure μ]
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ) :
    Integrable (fun u : Array X => oscillation u) μ := by
  exact StickyStar.range_integrable μ hsecond

theorem squared_distance_integrable (μ : Measure (Array X)) [IsFiniteMeasure μ]
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ)
    (v : Array X) : Integrable (fun u : Array X => (distance v u)^2) μ := by
  exact StickyStar.squared_distance_integrable μ hsecond v

theorem population_orbit_average (μ : Measure (Array X)) (hex : Exchangeable μ)
    (v : Array X) (hv : Integrable (fun u : Array X => (distance v u)^2) μ) :
    (∫ u, orbitObjective u v ∂μ) = populationObjective μ v := by
  exact StickyStar.population_orbit_average μ hex v hv

theorem population_baseline (μ : Measure (Array X)) :
    populationObjective μ (fun _ _ => 0) = ∫ u, (oscillation u)^2 ∂μ := by
  exact StickyStar.population_baseline μ

theorem population_gap [Nonempty (Frame X)]
    (μ : Measure (Array X)) [IsProbabilityMeasure μ]
    (hex : Exchangeable μ) (hu : ∀ᵐ u ∂μ, Ultrametric u)
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ)
    (v : Array X) (hv : Symmetric v) :
    populationObjective μ (fun _ _ => 0) +
      meanRange μ / (3 * (Fintype.card (Frame X) : ℝ)) * oscillation v ≤
        populationObjective μ v := by
  exact StickyStar.population_gap μ hex hu hsecond v hv

theorem meanRange_positive_iff (μ : Measure (Array X)) [IsFiniteMeasure μ]
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ) :
    0 < meanRange μ ↔ 0 < μ {u : Array X | 0 < oscillation u} := by
  exact StickyStar.meanRange_positive_iff μ hsecond

theorem population_star_law (μ : Measure (Array X)) [IsProbabilityMeasure μ]
    (hstar : ∀ᵐ u ∂μ, oscillation u = 0) (v : Array X) :
    populationObjective μ v = (oscillation v)^2 := by
  exact StickyStar.population_star_law μ hstar v

theorem population_unique_star [Nonempty (Frame X)]
    (μ : Measure (Array X)) [IsProbabilityMeasure μ]
    (hex : Exchangeable μ) (hu : ∀ᵐ u ∂μ, Ultrametric u)
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ)
    (v : Array X) (hv : Symmetric v)
    (hmin : populationObjective μ v ≤ populationObjective μ (fun _ _ => 0)) :
    ∃ c : ℝ, ∀ a b, a ≠ b → v a b = c := by
  exact StickyStar.population_unique_star μ hex hu hsecond v hv hmin

theorem population_approximate_bound [Nonempty (Frame X)]
    (μ : Measure (Array X)) [IsProbabilityMeasure μ]
    (hex : Exchangeable μ) (hu : ∀ᵐ u ∂μ, Ultrametric u)
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ)
    (hpositive : 0 < meanRange μ) (v : Array X) (hv : Symmetric v)
    (ε : ℝ) (happrox : populationObjective μ v ≤
      populationObjective μ (fun _ _ => 0) + ε) :
    oscillation v ≤ ε / (meanRange μ / (3 * (Fintype.card (Frame X) : ℝ))) := by
  exact StickyStar.population_approximate_bound μ hex hu hsecond hpositive v hv ε happrox

end StickyStarChallenge
