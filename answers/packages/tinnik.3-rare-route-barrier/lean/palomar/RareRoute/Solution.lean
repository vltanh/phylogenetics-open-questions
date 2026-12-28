module

public import RareRoute.Main
public import RareRoute.Survival

@[expose] public section
namespace RareRouteChallenge
open RareRoute
open RareRoute.Graph RareRoute.MTree RareRoute.Quartet RareRoute.BitLaw
variable {k : ℕ}

theorem arc_rank_increases (e : Arc k) : rank e.src < rank e.dst := by
  exact RareRoute.Graph.arc_rank_increases e

theorem vertex_count : Fintype.card (Vertex k) = 4*k+9 := by
  exact RareRoute.Graph.vertex_count

theorem arc_count : Fintype.card (Arc k) = 5*k+9 := by
  exact RareRoute.Graph.arc_count

theorem leaf_count : Fintype.card (Leaf k) = k+4 := by
  exact RareRoute.Graph.leaf_count

theorem cyclomatic_count :
    Fintype.card (Arc k) + 1 - Fintype.card (Vertex k) = k+1 := by
  exact RareRoute.Graph.cyclomatic_count

theorem core_connected (u v : Vertex k) (hu : IsCore u) (hv : IsCore v) :
    Reach CoreAdj u v := by
  exact RareRoute.Graph.core_connected u v hu hv

theorem bridge_iff_pendant (e : Arc k) :
    (¬Reach (DeletedAdj e) e.src e.dst) ↔ IsPendant e := by
  exact RareRoute.Graph.bridge_iff_pendant e

theorem arc_clock_decreases (e : Arc k) : clockAge e.dst < clockAge e.src := by
  exact RareRoute.Graph.arc_clock_decreases e

theorem terminalExit_eq_zero_iff (bits : Fin (k+1) → Bool) :
    prefixExit bits k le_rfl = 0 ↔ ∀ i, bits i = true := by
  exact RareRoute.Graph.terminalExit_eq_zero_iff bits

theorem full_contraction_is_emittedRaw (second : Bool) (bits : Fin (k+1) → Bool) :
    pruneContract second bits k le_rfl 1 =
      emittedRaw second k (prefixExit bits k le_rfl) := by
  exact RareRoute.Graph.full_contraction_is_emittedRaw second bits

theorem nonrare_literal_contractions_agree (bits : Fin (k+1) → Bool)
    (h : ¬∀ i, bits i = true) :
    contractedDisplay false bits = contractedDisplay true bits := by
  exact RareRoute.Graph.nonrare_literal_contractions_agree bits h

theorem rare_literal_contractions_distinct (bits : Fin (k+1) → Bool)
    (h : ∀ i, bits i = true) :
    contractedDisplay false bits ≠ contractedDisplay true bits := by
  exact RareRoute.Graph.rare_literal_contractions_distinct bits h

theorem sourceMass_continue (r : ℕ) (i : Fin (r+1)) :
    sourceMass (r+1) i.castSucc = sourceMass r i / 2 := by
  exact RareRoute.sourceMass_continue r i

theorem sourceMass_exit (r : ℕ) : sourceMass (r+1) (Fin.last (r+1)) = 1/2 := by
  exact RareRoute.sourceMass_exit r

theorem sourceMass_total (r : ℕ) : ∑ i, sourceMass r i = 1 := by
  exact RareRoute.sourceMass_total r

theorem literal_exit_expectation (k : ℕ) (f : ℕ → ℝ) :
    bitAverage (k+1) (fun bits => f (prefixExit bits k le_rfl)) =
      ∑ i : Fin (k+2), sourceMass (k+1) i * f i.val := by
  exact RareRoute.BitLaw.literal_exit_expectation k f

theorem uniform_bit_pushforward (k : ℕ) (i : Fin (k+2)) :
    (∑ bits : Fin (k+1) → Bool,
      if prefixExit bits k le_rfl = i.val then (1:ℝ) else 0) / (2:ℝ)^(k+1) =
        sourceMass (k+1) i := by
  exact RareRoute.BitLaw.uniform_bit_pushforward k i

theorem ladder_testing_bound (k m : ℕ)
    (test : (Fin m → MTree.Display) → ℝ)
    (range : ∀ d, 0 ≤ test d ∧ test d ≤ 1) :
    (1-epsilon (k+1))^m/2 ≤ networkRisk k m test := by
  exact RareRoute.ladder_testing_bound k m test range

theorem displayed_exact_risk (k m : ℕ) :
    networkRisk k m displayedTest = (1-epsilon (k+1))^m/2 := by
  exact RareRoute.displayed_exact_risk k m

theorem loci_lower_bound (k m : ℕ)
    (test : (Fin m → MTree.Display) → ℝ)
    (range : ∀ d, 0 ≤ test d ∧ test d ≤ 1)
    (accuracy : networkRisk k m test ≤ 1/4) :
    (2:ℝ)^k ≤ m := by
  exact RareRoute.loci_lower_bound k m test range accuracy

theorem fourSums_rareA (k : ℕ) :
    fourSums (emittedRaw false k 0) = (k+10,k+8,k+10) := by
  exact RareRoute.MTree.fourSums_rareA k

theorem fourSums_rareB (k : ℕ) :
    fourSums (emittedRaw true k 0) = (k+10,k+10,k+8) := by
  exact RareRoute.MTree.fourSums_rareB k

theorem fourSums_C (second : Bool) (k : ℕ) :
    fourSums (emittedRaw second k 1) = (k+7,k+11,k+11) := by
  exact RareRoute.MTree.fourSums_C second k

theorem fourSums_side (second : Bool) (k source : ℕ)
    (hs : 2 ≤ source) (hupper : source ≤ k+1) :
    fourSums (emittedRaw second k source) = (k+9,k+11,k+11) := by
  exact RareRoute.MTree.fourSums_side second k source hs hupper

theorem metricCF_route (second : Bool) (k : ℕ) (source : Fin (k+2)) (j : Fin 3) :
    metricCF (MTree.emittedRaw second k source.val) j = routeCF second k source j := by
  exact RareRoute.Quartet.metricCF_route second k source j

theorem routed_left (k : ℕ) : routedCF false k = p (epsilon (k+1)) := by
  exact RareRoute.Quartet.routed_left k

theorem routed_right (k : ℕ) : routedCF true k = q (epsilon (k+1)) := by
  exact RareRoute.Quartet.routed_right k

theorem fourSums_literal {k : ℕ} (second : Bool) (bits : Fin (k+1) → Bool) :
    fourSums (Graph.pruneContract second bits k le_rfl 1) =
      if Graph.prefixExit bits k le_rfl = 0 then
        if second then (k+10,k+10,k+8) else (k+10,k+8,k+10)
      else if Graph.prefixExit bits k le_rfl = 1 then
        (k+7,k+11,k+11)
      else (k+9,k+11,k+11) := by
  exact RareRoute.MTree.fourSums_literal second bits

theorem p_coordinate_lower {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (i : Fin 3) :
    1/8 ≤ p e i := by
  exact RareRoute.Quartet.p_coordinate_lower he heh i

theorem q_coordinate_lower {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (i : Fin 3) :
    1/8 ≤ q e i := by
  exact RareRoute.Quartet.q_coordinate_lower he heh i

theorem laws_distinct {e : ℝ} (he : 0 < e) : p e ≠ q e := by
  exact RareRoute.Quartet.laws_distinct he

theorem rho_bounds {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) :
    1-e^2/2 ≤ rho e ∧ rho e ≤ 1-e^2/6 := by
  exact RareRoute.Quartet.rho_bounds he heh

theorem sample_bounds {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (m : ℕ) :
    (rho e^m)^2/4 ≤ sampleRisk e m ∧ sampleRisk e m ≤ rho e^m/2 := by
  exact RareRoute.Quartet.sample_bounds he heh m

theorem sample_bounds_explicit {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (m : ℕ) :
    (1-(m:ℝ)*e^2)/4 ≤ sampleRisk e m ∧
      sampleRisk e m ≤ (1-e^2/6)^m/2 := by
  exact RareRoute.Quartet.sample_bounds_explicit he heh m

theorem quartet_loci_lower (k m : ℕ)
    (accuracy : sampleRisk (epsilon (k+1)) m ≤ 1/8) :
    (2:ℝ)^(2*k+1) ≤ m := by
  exact RareRoute.Quartet.quartet_loci_lower k m accuracy

theorem sufficient_loci {e δ : ℝ} (he : 0 < e) (heh : e ≤ 1/2)
    (hd : 0 < δ) (m : ℕ)
    (hm : Real.log (1/(2*δ))/(e^2/6) ≤ m) : sampleRisk e m ≤ δ := by
  exact RareRoute.Quartet.sufficient_loci he heh hd m hm

theorem ladder_sufficient_loci {δ : ℝ} (hd : 0 < δ) (k m : ℕ)
    (hm : 6*(4:ℝ)^(k+1)*Real.log (1/(2*δ)) ≤ m) :
    sampleRisk (epsilon (k+1)) m ≤ δ := by
  exact RareRoute.Quartet.ladder_sufficient_loci hd k m hm

theorem affinity_identity {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) :
    hellingerSq p q = 2 * (1 - affinity p q) := by
  exact RareRoute.affinity_identity p q hp hq

theorem iid_pair_bounds {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) (m : ℕ) :
    (affinity p q ^ m)^2 / 4 ≤ pairRisk p q m ∧
      pairRisk p q m ≤ affinity p q ^ m / 2 := by
  exact RareRoute.iid_pair_bounds p q hp hq m

theorem pair_lower {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) (m : ℕ) :
    (1 - m * hellingerSq p q) / 4 ≤ pairRisk p q m := by
  exact RareRoute.pair_lower p q hp hq m

theorem centered_second_moment {X : Type*} [Fintype X]
    (p f : X → ℝ) (hp : IsLaw p) (hf : (∑ x, p x * f x) = 0) (m : ℕ) :
    (∑ w : Fin m → X, productMass p w * (∑ j, f (w j)) ^ 2) =
      m * ∑ x, p x * f x ^ 2 := by
  exact RareRoute.centered_second_moment p f hp hf m

theorem frequency_variance {X : Type*} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (hp : IsLaw p) (x : X) (m : ℕ) (hm : 0 < m) :
    (∑ w : Fin m → X, productMass p w * (empirical w x - p x)^2) =
      p x * (1 - p x) / m := by
  exact RareRoute.frequency_variance p hp x m hm

theorem empirical_risk {X : Type*} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (hp : IsLaw p) (m : ℕ) (hm : 0 < m) :
    (∑ w : Fin m → X, productMass p w * hellingerSq p (empirical w)) ≤
      ((Fintype.card X : ℝ) - 1) / m := by
  exact RareRoute.empirical_risk p hp m hm

theorem class_necessity {X T Θ : Type*} [Fintype X] [DecidableEq T]
    (P : Θ → X → ℝ) (label : Θ → T) (valid : ∀ t, IsLaw (P t))
    (m : ℕ) (d : (Fin m → X) → T) (δ : ℝ)
    (accuracy : ∀ t, classError (P t) (label t) d ≤ δ) :
    ∀ u v, label u ≠ label v → 1-4*δ ≤ m * hellingerSq (P u) (P v) := by
  exact RareRoute.class_necessity P label valid m d δ accuracy

theorem hellinger_triangle_sq {X : Type*} [Fintype X] (p q r : X → ℝ) :
    hellingerSq p q ≤ 2 * (hellingerSq p r + hellingerSq q r) := by
  exact RareRoute.hellinger_triangle_sq p q r

theorem class_sufficiency {X T Θ : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq T] [Nonempty T] (P : Θ → X → ℝ) (label : Θ → T)
    (valid : ∀ t, IsLaw (P t)) (γ : ℝ) (hg : 0 < γ) (sep : Separated P label γ)
    (m : ℕ) (hm : 0 < m) :
    ∃ d : (Fin m → X) → T, ∀ t, classError (P t) (label t) d ≤
      4 * ((Fintype.card X : ℝ) - 1) / (m * γ) := by
  exact RareRoute.class_sufficiency P label valid γ hg sep m hm

theorem class_criterion {X T Θ : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq T] [Nonempty T] (P : Θ → X → ℝ) (label : Θ → T)
    (valid : ∀ t, IsLaw (P t)) :
    (∃ γ : ℝ, 0 < γ ∧ Separated P label γ) ↔
      ∃ m : ℕ, 0 < m ∧ ∃ d : (Fin m → X) → T, ∀ t, classError (P t) (label t) d ≤ 1/8 := by
  exact RareRoute.class_criterion P label valid

theorem dated_risk (d : ℝ) (hn : 0 ≤ d) (hu : d ≤ 1) (m : ℕ) :
    pairRisk (datingLeft d) (datingRight d) m = (1-d)^m / 2 := by
  exact RareRoute.dated_risk d hn hu m

theorem triple_survival (t : ℝ) :
    Real.exp (-3*t) + (∫ s in (0:ℝ)..t, Real.exp (-3*s) * Real.exp (-(t-s))) =
      (Real.exp (-t) + Real.exp (-t)^3)/2 := by
  exact RareRoute.triple_survival t

theorem triple_half :
    Real.exp (-3*Real.log 2) +
      (∫ s in (0:ℝ)..Real.log 2, Real.exp (-3*s) * Real.exp (-(Real.log 2-s))) =
      5/16 := by
  exact RareRoute.triple_half

theorem cherry_background (e : ℝ) (he : 0 ≤ e) (u : ℕ → ℝ)
    (h0 : u 0 ≤ 2) (hn : ∀ i, 0 ≤ u i) (step : ∀ i, u (i+1) ≤ 5/16 * u i)
    (k : ℕ) :
    2*e + e * (∑ i ∈ Finset.range k, (2:ℝ)^(i+1) * u (i+1)) ≤ 16*e/3 := by
  exact RareRoute.cherry_background e he u h0 hn step k

theorem cherry_affinity (b d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : 2*b+d ≤ 1) :
    IsLaw (cherryLeft b d) ∧ IsLaw (cherryRight b d) ∧
    (1 - affinity (cherryLeft b d) (cherryRight b d)) *
      (Real.sqrt (b+d) + Real.sqrt b)^2 = d^2 ∧
    2*b+d ≤ (Real.sqrt (b+d) + Real.sqrt b)^2 ∧
    (Real.sqrt (b+d) + Real.sqrt b)^2 ≤ 2*(2*b+d) := by
  exact RareRoute.cherry_affinity b d hb hd hs

theorem noisy_separation (e b η : ℝ) (he : 0 < e) (he' : e ≤ 1/2)
    (hb : 0 ≤ b) (hs : 2*b+e/2 ≤ 1) (hc : 2*b+e/2 ≤ 16*e/3)
    (hη : 0 ≤ η) (hη' : η ≤ 1) :
    let B := (1-η)*b + η/3
    let d := (1-η)*e/2
    IsLaw (cherryLeft B d) ∧ IsLaw (cherryRight B d) ∧
    3/128 * signal e η ≤ 1-affinity (cherryLeft B d) (cherryRight B d) ∧
    1-affinity (cherryLeft B d) (cherryRight B d) ≤ 3/5 * signal e η := by
  exact RareRoute.noisy_separation e b η he he' hb hs hc hη hη'

theorem noisy_risk (e b η : ℝ) (he : 0 < e) (he' : e ≤ 1/2)
    (hb : 0 ≤ b) (hs : 2*b+e/2 ≤ 1) (hc : 2*b+e/2 ≤ 16*e/3)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (m : ℕ) :
    let B := (1-η)*b + η/3
    let d := (1-η)*e/2
    let R := pairRisk (cherryLeft B d) (cherryRight B d) m
    (1 - 6/5 * m * signal e η) / 4 ≤ R ∧ R ≤ (1 - 3/128 * signal e η)^m / 2 := by
  exact RareRoute.noisy_risk e b η he he' hb hs hc hη hη' m

end RareRouteChallenge
