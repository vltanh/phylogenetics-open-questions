import GlassSampling.Main

namespace GlassSamplingChallenge
open GlassSampling Polynomial MeasureTheory

theorem build_spec {α : Type*} (D : Triangular α) (seed : α → ℝ) (s : α) :
    Bounded (build D seed s) (D.exponent s) ∧
    (build D seed s).coeff 0 = 0 ∧
    (build D seed s).eval 1 = seed s ∧
    euler (build D seed s) = C (D.exponent s : ℝ) * build D seed s -
      ((D.edges s).attach.map (fun e => C e.val.1 * build D seed e.val.2)).sum := by
  exact GlassSampling.build_spec D seed s

theorem backward_unique {α : Type*} (D : Triangular α) (seed : α → ℝ)
    (P Q : α → Poly) (hP : Backward D seed P) (hQ : Backward D seed Q) : P = Q := by
  exact GlassSampling.backward_unique D seed P Q hP hQ

theorem count_rate (s : Counts) : (countExponent s : ℝ) = totalRate s := by
  exact GlassSampling.count_rate s

theorem rate_partition (s : Counts) :
    totalRate s = goodRate s + badRate s + withinA s + withinB s + withinC s := by
  exact GlassSampling.rate_partition s

theorem kingman_spectral_family :
    ∃ D : Triangular Counts, D.exponent = countExponent ∧ D.edges = children ∧
      Backward D (fun _ => 1) (build D (fun _ => 1)) ∧
      Backward D goodRate (build D goodRate) ∧
      Backward D badRate (build D badRate) ∧
      (∀ s, euler (build D (fun _ => 1) s) = build D goodRate s + build D badRate s) := by
  exact GlassSampling.kingman_spectral_family

theorem weighted_conserves {α : Type*} (U : Finset α) (ρ : α → ℝ)
    (S G E : α → Poly) (h : ∀ s ∈ U, euler (S s) = G s + E s) :
    Conserves (weightedMark U ρ S G E) := by
  exact GlassSampling.weighted_conserves U ρ S G E h

theorem weighted_vanishes {α : Type*} (U : Finset α) (ρ : α → ℝ)
    (S G E : α → Poly)
    (h : ∀ s ∈ U, (S s).coeff 0 = 0 ∧ (G s).coeff 0 = 0 ∧ (E s).coeff 0 = 0) :
    Vanishes (weightedMark U ρ S G E) := by
  exact GlassSampling.weighted_vanishes U ρ S G E h

theorem area_euler (p : Poly) : area (euler p) = p.eval 1 - p.coeff 0 := by
  exact GlassSampling.area_euler p

theorem area_integral (p : Poly) (h0 : p.coeff 0 = 0) :
    (∫ t : ℝ in Set.Ioi 0, trace p t) = area p := by
  exact GlassSampling.area_integral p h0

theorem trace_derivative (p : Poly) (t : ℝ) :
    HasDerivAt (trace p) (-trace (euler p) t) t := by
  exact GlassSampling.trace_derivative p t

theorem multilocus_formula (ps : List Marked) (hne : ps ≠ [])
    (hc : ∀ p ∈ ps, Conserves p) (hv : ∀ p ∈ ps, Vanishes p) :
    (∫ t : ℝ in Set.Ioi 0, trace (combine ps).bad t) = totalError (combine ps) ∧
    totalSuccess (combine ps) + totalError (combine ps) = 1 ∧
    (combine ps).survival = (ps.map Marked.survival).prod := by
  exact GlassSampling.multilocus_formula ps hne hc hv

theorem join_degree (p q : Marked) (a b : ℕ)
    (hp : Bounded p.survival a ∧ Bounded p.good a ∧ Bounded p.bad a)
    (hq : Bounded q.survival b ∧ Bounded q.good b ∧ Bounded q.bad b) :
    Bounded (join p q).survival (a + b) ∧
    Bounded (join p q).good (a + b) ∧ Bounded (join p q).bad (a + b) := by
  exact GlassSampling.join_degree p q a b hp hq

theorem outgroup_extension (ab wrong extra : List ℝ) :
    Wins ab (wrong ++ extra) → Wins ab wrong := by
  exact GlassSampling.outgroup_extension ab wrong extra

theorem rootRescue_outgroup (m : ℕ) : rootRescue ((0, 0), m) = outgroupRescue m := by
  exact GlassSampling.rootRescue_outgroup m

theorem outgroup_rescue_exact (m : ℕ) : outgroupRescue m = 2 / (3 * ((m : ℝ) + 2)) := by
  exact GlassSampling.outgroup_rescue_exact m

theorem outgroup_rescue_decreases (m : ℕ) :
    rootRescue ((0, 0), m + 1) < rootRescue ((0, 0), m) := by
  exact GlassSampling.outgroup_rescue_decreases m

theorem small_rescue_table :
    rootRescue ((0, 0), 0) = 1/3 ∧ rootRescue ((0, 0), 1) = 2/9 ∧
    rootRescue ((0, 1), 0) = 7/18 ∧ rootRescue ((0, 1), 1) = 47/180 ∧
    rootRescue ((1, 0), 0) = 7/18 ∧ rootRescue ((1, 0), 1) = 47/180 ∧
    rootRescue ((1, 1), 0) = 43/90 ∧ rootRescue ((1, 1), 1) = 1/3 := by
  exact GlassSampling.small_rescue_table

theorem two_allele_forward (x : ℝ) :
    (∀ i j : Fin 2, (abPoly x i j).eval 1 =
      (if i = 1 then x else 1-x) * (if j = 1 then x else 1-x)) ∧
    euler (abPoly x 1 1) = C 6 * abPoly x 1 1 ∧
    euler (abPoly x 1 0) = C 3 * abPoly x 1 0 - abPoly x 1 1 ∧
    euler (abPoly x 0 1) = C 3 * abPoly x 0 1 - abPoly x 1 1 ∧
    euler (abPoly x 0 0) = abPoly x 0 0 - abPoly x 1 0 - abPoly x 0 1 := by
  exact GlassSampling.two_allele_forward x

theorem abPoly_eval (x y : ℝ) (i j : Fin 2) : (abPoly x i j).eval y = abTwo x y i j := by
  exact GlassSampling.abPoly_eval x y i j

theorem doubled_formula (x y : ℝ) : doubledError x y = doubledPolynomial x y := by
  exact GlassSampling.doubled_formula x y

theorem budget_phase (x : ℝ) :
    doubledError x (1/2) - twoLocusError (1/2) = phaseCubic x / 17280 := by
  exact GlassSampling.budget_phase x

theorem finite_budget_reversal :
    doubledError (4/5) (1/2) = 6641/45000 ∧
    doubledError (1/2) (1/2) = 1247/5760 ∧
    doubledError (4/5) (1/2) < twoLocusError (1/2) ∧
    twoLocusError (1/2) < doubledError (1/2) (1/2) := by
  exact GlassSampling.finite_budget_reversal

theorem phase_strictAnti : StrictAntiOn phaseCubic (Set.Icc 0 1) := by
  exact GlassSampling.phase_strictAnti

theorem phase_unique_root : ∃! x : ℝ,
    x ∈ Set.Icc (179/250) (717/1000) ∧ phaseCubic x = 0 := by
  exact GlassSampling.phase_unique_root

theorem phase_sign {r x : ℝ} (hr : r ∈ Set.Icc 0 1) (hx : x ∈ Set.Icc 0 1)
    (hzero : phaseCubic r = 0) : phaseCubic x < 0 ↔ r < x := by
  exact GlassSampling.phase_sign hr hx hzero

end GlassSamplingChallenge
