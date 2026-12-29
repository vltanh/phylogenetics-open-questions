module

public import TriangleRegions

@[expose] public section

namespace TriangleRegionsChallenge
open TriangleRegions Filter Set Topology
open scoped Classical

theorem mirror_cycle {c : Cycle} {m : Mode} (h : c.valid m) : c.mirror.valid m := by
  exact TriangleRegions.Cycle.mirror_valid h

theorem mirror_data (p : Params) : p.mirror.observe = p.observe.mirror := by
  exact TriangleRegions.Params.mirror_value p

theorem cancel_stems {p : Params} {m : Mode} (h : p.valid m) : p.observe.ratios = p.cycle.ratios := by
  exact TriangleRegions.Params.valid.ratios h

theorem product_gap (c : Cycle) : c.P*c.Q - c.x = c.mix * (1-c.x)^2 := by
  exact TriangleRegions.Cycle.product_gap c

theorem odds_recover {p : Params} {m : Mode} (h : p.valid m) :
    p.observe.feasible p.cycle.odds m ∧ p.observe.lift p.cycle.odds = p := by
  exact TriangleRegions.Params.valid.chart h

theorem odds_inverse {d : Values} {r : ℝ} {m : Mode} (h : d.feasible r m) :
    (d.lift r).observe = d ∧ (d.lift r).cycle.odds = r := by
  exact TriangleRegions.Values.feasible.inverse h

theorem exact_image (d : Values) (m : Mode) : d.attainable m ↔ ∃ r, d.feasible r m := by
  exact TriangleRegions.Values.chart d m

theorem ratio_image (v : Ratio) (m : Mode) : v.attainable m ↔ ∃ r, v.feasible r m := by
  exact TriangleRegions.Ratio.chart v m

open TriangleRegions.Test in
theorem root_bound (d : Values) : (Test.roots (polys d)).card ≤ 16 := by
  exact TriangleRegions.Test.size d

open TriangleRegions.Test in
theorem finite_image (d : Values) (m : Mode) :
    d.attainable m ↔ ∃ r ∈ samples d, d.feasible r m := by
  exact TriangleRegions.Test.finite_image d m

theorem ratio_gap {c : Cycle} {m : Mode} (h : c.valid m) :
    c.K*(c.ratios.a+c.ratios.b+2*c.ratios.u) =
      c.ratios.u*(c.g*c.h+(1-c.g)*c.k+2) := by
  exact TriangleRegions.Cycle.ratio_gap h

theorem orientation {c : Cycle} {m : Mode} (h : c.valid m) :
    0 < c.ratios.a+c.ratios.b+2*c.ratios.u ∧ (0 < c.ratios.a ∨ 0 < c.ratios.b) := by
  exact TriangleRegions.Cycle.orientation h

theorem limited_competition {p : Params} (h : p.valid .allowed) :
    ¬ (p.observe.swapY.attainable .closed ∧ p.observe.swapZ.attainable .closed) := by
  exact TriangleRegions.limited_competition h

theorem published_tests :
    ∃ p : Params, p.valid .allowed ∧ identifiable p ∧
      p.observe.ratios = (15/289,-6/289,9/289) ∧
      p.observe.swapY.ratios = (15/289,-9/289,6/289) ∧
      p.observe.swapY.y < 1 ∧ p.observe.swapY.z < 1 ∧
      2/3 < 1+p.observe.swapY.ratios.a ∧ 2/3 < 1+p.observe.swapY.ratios.b ∧
      0 < p.observe.swapY.ratios.u ∧
      0 < p.observe.swapY.ratios.a+p.observe.swapY.ratios.b+2*p.observe.swapY.ratios.u := by
  exact TriangleRegions.published_tests

theorem ratio_perturb {v : Ratio} {r : ℝ} {m : Mode} (h : v.feasible r m) (sep : ¬ collision v.edge r) :
    ∃ᶠ t in 𝓝 r, v.feasible t .strict := by
  exact TriangleRegions.Ratio.feasible.perturb h sep

theorem fibre_perturb {d : Values} {r : ℝ} {m : Mode} (h : d.feasible r m) (sep : ¬ collision d.face r)
    (fold : ¬ d.foldX r) : ∃ᶠ t in 𝓝 r, d.feasible t .strict := by
  exact TriangleRegions.Values.feasible.perturb h sep fold

theorem competitor_perturb {d : Values} {r : ℝ} (h : d.feasible r .allowed) (mix : d.ratios.mixed) :
    ∃ᶠ t in 𝓝 r, d.feasible t .strict := by
  exact TriangleRegions.Values.feasible.allowed_rise h mix

theorem strict_ratios {v : Ratio} (h : v.attainable .allowed) : v.attainable .strict := by
  exact TriangleRegions.Ratio.strict_image h

theorem open_ratios : IsOpen {v : Ratio | v.attainable .allowed} := by
  exact TriangleRegions.Ratio.open_image

theorem ratio_closure {v : Ratio} (h : v.valid) :
    v ∈ closure {w : Ratio | w.attainable .allowed} ↔
      v.attainable .closed ∨ (v.b = 0 ∧ v.u ≤ v.a) ∨ (v.a = 0 ∧ v.u ≤ v.b) := by
  exact TriangleRegions.Ratio.ends_iff h

theorem ratio_boundary {v : Ratio} (h : v.valid) :
    v ∈ frontier {w : Ratio | w.attainable .allowed} ↔
      ¬v.attainable .allowed ∧
        ((∃ r, v.feasible r .closed ∧ v.corner r) ∨
          (v.b = 0 ∧ v.u ≤ v.a) ∨ (v.a = 0 ∧ v.u ≤ v.b)) := by
  exact TriangleRegions.Ratio.frontier_iff h

theorem observation_closure {d : Values} (s : d.pos) (nz : d.ratios ≠ (0,0,0)) :
    d ∈ closure {e : Values | e.attainable .allowed} ↔ d.attainable .closed := by
  exact TriangleRegions.Values.limit_iff s nz

theorem product_closure {d : Values} (s : d.pos) (z : d.ratios = (0,0,0)) :
    d ∈ closure {e : Values | e.attainable .allowed} ↔ d.x ≤ 1 ∧ d.y ≤ 1 ∧ d.z ≤ 1 := by
  exact TriangleRegions.Values.zero_limit s z

theorem strict_interior (d : Values) :
    d ∈ interior {e : Values | e.attainable .allowed} ↔ d.attainable .strict := by
  exact TriangleRegions.Values.interior_iff d

theorem exact_image_boundary {d : Values} (s : d.pos) :
    d ∈ frontier {e : Values | e.attainable .allowed} ↔
      (d.ratios = (0,0,0) ∧ d.x ≤ 1 ∧ d.y ≤ 1 ∧ d.z ≤ 1) ∨
      (d.attainable .closed ∧ ¬d.attainable .strict) := by
  exact TriangleRegions.Values.frontier_iff s

theorem observation_boundary {d : Values} (s : d.pos)
    (h : d ∈ frontier {e : Values | e.attainable .allowed}) :
    d.ratios = (0,0,0) ∨
      ∃ r, d.feasible r .closed ∧ (collision d.face r ∨ d.foldX r) := by
  exact TriangleRegions.Values.envelope s h

theorem fold_certificate {d : Values} {r : ℝ} (h : d.feasible r .closed) (e : d.foldX r) :
    (d.ratios.u-d.x*(d.ratios.a+d.ratios.b))^2 =
        4*d.x^2*d.ratios.a*d.ratios.u*d.ratios.b ∧
    ∀ t : ℝ, t ≠ r → d.J t < 0 := by
  exact TriangleRegions.Values.fold_certificate h e

theorem fold_excluded {d : Values} {r : ℝ} (h : d.feasible r .closed) (e : d.foldX r) :
    (∀ t, d.feasible t .closed ↔ t = r) ∧ ¬d.attainable .allowed ∧
    d ∈ frontier {z : Values | z.attainable .allowed} := by
  exact TriangleRegions.Values.fold_excluded h e

theorem fold_witness {d : Values} (e : d = (7/8,3/8,3/8,11/32,11/32,1/8)) :
    d.feasible 3 .closed ∧ d.foldX 3 ∧
    (∀ i : Face, d.face i 3 = 0 ↔ i = .stemX) ∧ ¬d.attainable .allowed ∧
    d ∈ frontier {z : Values | z.attainable .allowed} := by
  exact TriangleRegions.fold_witness e

theorem isolated_witness {d : Values} (e : d = (9/16,27/40,27/40,63/160,63/160,81/200)) :
    (∀ r, d.feasible r .allowed ↔ r = 3) ∧ d.attainable .allowed ∧
    d ∈ frontier {z : Values | z.attainable .allowed} := by
  exact TriangleRegions.isolated_witness e

theorem frequency_transfer {p : Params} (h : p.valid .allowed) (mix : p.observe.ratios.mixed)
    {T : Values → Prop} (freq : ∃ᶠ e in 𝓝 p.observe, T e) :
    ∃ᶠ q in 𝓝 p, q.valid .allowed ∧ T q.observe := by
  exact TriangleRegions.Params.valid.pullback h mix freq

theorem parameter_frontier (p : Params) :
    boundary (fun q : Params => q.valid .allowed) identifiable p ↔
      p.valid .allowed ∧ identifiable p ∧
        (p.observe.swapY.attainable .closed ∨ p.observe.swapZ.attainable .closed) := by
  exact TriangleRegions.parameter_frontier p

theorem parameter_collision {p : Params}
    (h : boundary (fun q : Params => q.valid .allowed) identifiable p) :
    (∃ r, p.observe.swapY.feasible r .closed ∧ collision p.observe.swapY.face r) ∨
      (∃ r, p.observe.swapZ.feasible r .closed ∧ collision p.observe.swapZ.face r) := by
  exact TriangleRegions.parameter_collision h

theorem sharp_frontier :
    ∃ p : Params, p.valid .strict ∧
      p.observe = (1/2,1/2,1/2,24/91,12/49,22/91) ∧ identifiable p ∧
      boundary (fun q : Params => q.valid .allowed) identifiable p := by
  exact TriangleRegions.sharp_frontier

theorem constant_regions {s : Set Params} (h : IsPreconnected s)
    (v : ∀ p ∈ s, p.valid .allowed)
    (y : ∀ p ∈ s, ∀ r, p.observe.swapY.feasible r .closed → ¬ collision p.observe.swapY.face r)
    (z : ∀ p ∈ s, ∀ r, p.observe.swapZ.feasible r .closed → ¬ collision p.observe.swapZ.face r) :
    (∀ p ∈ s, identifiable p) ∨ (∀ p ∈ s, ¬ identifiable p) := by
  exact TriangleRegions.parameter_components h v y z

open TriangleRegions.Barrier in
theorem image_surface {d : Values} (h : d.pos) (v : d ∈ frontier {e : Values | e.attainable .allowed}) :
    d.ratios = (0,0,0) ∨ surface d ∨ discriminant d = 0 := by
  exact TriangleRegions.Barrier.image h v

open TriangleRegions.Barrier in
theorem parameter_surface {p : Params}
    (s : boundary (fun q : Params => q.valid .allowed) identifiable p) :
    surface p.observe.swapY ∨ surface p.observe.swapZ := by
  exact TriangleRegions.Barrier.boundary_locus s

open TriangleRegions.Barrier in
theorem proper_surface :
    ∃ p : Params, p.valid .strict ∧ ¬surface p.observe.swapY ∧ ¬surface p.observe.swapZ := by
  exact TriangleRegions.Barrier.proper

open TriangleRegions.Profile in
theorem panel_match {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] {d : Values} {v : Panel A B C}
    (h : d.pos) (u : v.pos) (T : Set (Panel A B C)) :
    (∃ t ∈ T, ∃ p : Params, p.valid .allowed ∧ t.read p.observe = v.read d) ↔
      ∃ w ∈ weights v T, w.supports .allowed d := by
  exact TriangleRegions.Profile.panel_match h u T

open TriangleRegions.Profile in
theorem profile_closure {E : Type} [TopologicalSpace E] {x : E} {d : Values} {S : E → Set Weight}
    (s : bounded S) (h : d.pos) (mix : d.ratios.mixed) :
    (∃ᶠ z in 𝓝 (x,d), accepts S z.1 z.2) ↔ limit S x d := by
  exact TriangleRegions.Profile.limit_iff s h mix

open TriangleRegions.Profile in
theorem robust_exclusion {E : Type} {d : Values} {S : E → Set Weight} {t : ℝ} (s : bounded S) (h : d.pos)
    (mix : d.ratios.mixed) (e : 1 < t) :
    ∀ᶠ b in 𝓝 d, ∀ y, accepts S y (inflate t d) → accepts S y b := by
  exact TriangleRegions.Profile.robust s h mix e

open TriangleRegions.Profile in
theorem profile_boundary {E : Type} [TopologicalSpace E] {Y Z : E → Set Weight} (a : bounded Y)
    (b : bounded Z) (x : E) (p : Params) :
    boundary (fun z : E × Params => z.2.valid .allowed) (identifiableAt Y Z) (x,p) ↔
      p.valid .allowed ∧
        (∀ t, 1 < t → ∃ᶠ y in 𝓝 x, ¬ contest Y Z y (inflate t p.observe)) ∧
        candidate Y Z x p.observe := by
  exact TriangleRegions.Profile.frontier a b x p

open TriangleRegions.Profile in
theorem fixed_boundary {Y Z : Set Weight} (a : bounded (fun _ : Unit => Y))
    (b : bounded (fun _ : Unit => Z)) (p : Params) :
    boundary (fun q : Params => q.valid .allowed)
        (fun q => ¬((∃ w ∈ Y, w.supports .allowed q.observe.swapY) ∨
          ∃ w ∈ Z, w.supports .allowed q.observe.swapZ)) p ↔
      p.valid .allowed ∧
      ¬((∃ w ∈ Y, w.supports .allowed p.observe.swapY) ∨
          ∃ w ∈ Z, w.supports .allowed p.observe.swapZ) ∧
      ((∃ w ∈ closure Y, w.positive ∧ w.supports .closed p.observe.swapY) ∨
        ∃ w ∈ closure Z, w.positive ∧ w.supports .closed p.observe.swapZ) := by
  exact TriangleRegions.Profile.static_frontier a b p

open TriangleRegions.Small TriangleRegions.Small.Input in
theorem singleton_scales {p : Input} (h : p.valid) :
    p.aboveS.m = p.a*p.b*p.c.x ∧ p.aboveA.m = p.a*p.b*p.c.M := by
  exact TriangleRegions.Small.Input.valid.raw h

open TriangleRegions.Small TriangleRegions.Small.Point in
theorem singleton_image (z : Point) : z.inS ↔ z.sTest := by
  exact TriangleRegions.Small.Point.inS_iff z

open TriangleRegions.Small TriangleRegions.Small.Point in
theorem gain_reduction (z : Point) : z.inA ↔ z.pos ∧ cut z.ρ z.A z.B := by
  exact TriangleRegions.Small.Point.cut_iff z

open TriangleRegions.Small TriangleRegions.Small.Point in
theorem large_image (z : Point) : z.inA ↔ z.aTest := by
  exact TriangleRegions.Small.Point.inA_iff z

open TriangleRegions.Small in
theorem threshold {ρ A B : ℝ} (u : 0 < ρ) (a : 0 < A) (p : 0 < B) :
    cut ρ A B ↔ admissible ρ B ∧ A < bound ρ B := by
  exact TriangleRegions.Small.cut_bound u a p

open TriangleRegions.Small in
theorem fibre_nonempty {ρ B : ℝ} (u : 0 < ρ) (p : 0 < B) :
    (fibre ρ B).Nonempty ↔ admissible ρ B := by
  exact TriangleRegions.Small.fibre_nonempty u p

open TriangleRegions.Small in
theorem bound_sup {ρ B : ℝ} (u : 0 < ρ) (p : 0 < B) (h : admissible ρ B) :
    IsLUB (fibre ρ B) (bound ρ B) := by
  exact TriangleRegions.Small.bound_sup u p h

open TriangleRegions.Small in
theorem bound_attained {ρ B : ℝ} (u : 0 < ρ) (p : 0 < B) (h : admissible ρ B) :
    bound ρ B ∈ fibre ρ B ↔ ρ = 1 := by
  exact TriangleRegions.Small.bound_attained u p h

open TriangleRegions.Small TriangleRegions.Small.Point in
theorem identify_singleton {z : Point} (s : z.inS) :
    z.identifiedS ↔ 0 ≤ I z.ρ z.A ∧ 0 ≤ I z.ρ z.B := by
  exact TriangleRegions.Small.Point.identifiedS_iff s

open TriangleRegions.Small TriangleRegions.Small.Point in
theorem identify_large {z : Point} (h : z.inA) :
    z.identifiedA ↔ 1 < z.ρ ∧ (1 ≤ z.A ∨ V z.ρ z.B z.A ≤ 0) := by
  exact TriangleRegions.Small.Point.identifiedA_iff h

open TriangleRegions.Small TriangleRegions.Small.Input in
theorem singleton_stems (p : Input) :
    boundary valid (fun q => q.aboveS.identifiedS) p ↔ p.valid ∧ p.aboveS.sFront := by
  exact TriangleRegions.Small.Input.S_boundary p

open TriangleRegions.Small TriangleRegions.Small.Input in
theorem large_stems (p : Input) :
    boundary valid (fun q => q.aboveA.identifiedA) p ↔ p.valid ∧ p.aboveA.aFront := by
  exact TriangleRegions.Small.Input.A_boundary p

open TriangleRegions.Small TriangleRegions.Small.Point in
theorem singleton_frontier (z : Point) :
    boundary inS identifiedS z ↔ z.inS ∧ z.sFront := by
  exact TriangleRegions.Small.Point.S_boundary z

open TriangleRegions.Small TriangleRegions.Small.Point in
theorem large_frontier (z : Point) :
    boundary inA identifiedA z ↔ z.inA ∧ z.aFront := by
  exact TriangleRegions.Small.Point.A_boundary z

open TriangleRegions.Small TriangleRegions.Small.Point in
theorem singleton_example :
    ∃ z : Point, z.inS ∧ I z.ρ z.A = 0 ∧ I z.ρ z.B < 0 ∧ ¬z.identifiedS := by
  exact TriangleRegions.Small.Point.S_example

open TriangleRegions.Small TriangleRegions.Small.Point in
theorem large_example :
    ∃ z : Point, z.inA ∧ 1 < z.A ∧ V z.ρ z.B z.A = 0 ∧ z.identifiedA := by
  exact TriangleRegions.Small.Point.A_example

open TriangleRegions.Small in
theorem singleton_range {ρ : ℝ} (u : 0 < ρ) (y : ρ < 1) :
    (∃ z : Point, z.ρ = ρ ∧ z.inS ∧ z.identifiedS) ↔ ρ^2+4*ρ < 4 := by
  exact TriangleRegions.Small.singleton_range u y

open TriangleRegions.Small in
theorem increasing_diagonal {ρ : ℝ} (h : 1 < ρ) : StrictMono (diagonal ρ) := by
  exact TriangleRegions.Small.diagonal_strict h

open TriangleRegions.Small in
theorem diagonal_root {ρ : ℝ} (h : 1 < ρ) :
    ∃! t, 0 < t ∧ ρ*t < 1 ∧ diagonal ρ t = 0 := by
  exact TriangleRegions.Small.diagonal_root h

open TriangleRegions.Small TriangleRegions.Small.Point in
theorem beyond_diagonal {z : Point} (s : z.inA) (h : z.identifiedA) :
    z.B < z.A ∧ 0 < diagonal z.ρ z.A := by
  exact TriangleRegions.Small.Point.past_diagonal s h

open TriangleRegions.Small TriangleRegions.Small.Point in
theorem mirror_arc (z : Point) :
    boundary inA identifiedA z ↔ z.pos ∧ 1 < z.ρ ∧ z.ρ*z.A < 1 ∧
      0 < diagonal z.ρ z.A ∧ z.B = Kᵤ z.ρ z.A := by
  exact TriangleRegions.Small.Point.mirror_arc z

open TriangleRegions.Small in
theorem gain_range (s : ℝ) :
    (∃ c : Cycle, c.valid .allowed ∧ c.K = s) ↔ 0 < s ∧ s < 5/4 := by
  exact TriangleRegions.Small.K_range s

open TriangleRegions.Small in
theorem large_interval (s : ℝ) : large s ↔ 0 < s ∧ s < 5/4 := by
  exact TriangleRegions.Small.large_iff s

open TriangleRegions.Small in
theorem small_interval (s : ℝ) : small s ↔ 0 < s ∧ s < 1 := by
  exact TriangleRegions.Small.small_iff s

open TriangleRegions.Small in
theorem pair_identified {s : ℝ} (h : large s) : ¬ small s ↔ 1 ≤ s := by
  exact TriangleRegions.Small.large_identified h

open TriangleRegions.Small in
theorem pair_frontier (s : ℝ) :
    boundary large (fun t => ¬ small t) s ↔ s = 1 := by
  exact TriangleRegions.Small.large_boundary s

open TriangleRegions.Small in
theorem pair_stem (c : Cycle) (p : ℝ) :
    boundary (fun x : Cycle × ℝ => x.1.valid .allowed ∧ 0 < x.2 ∧ x.2 < 1)
        (fun x => ¬ small (x.2*x.1.K)) (c,p) ↔
      c.valid .allowed ∧ 0 < p ∧ p < 1 ∧ p*c.K = 1 := by
  exact TriangleRegions.Small.large_parameter c p

theorem product_excluded {d : Values} (h : d.yz = d.y*d.z) (m : Mode) :
    ¬d.attainable m := by
  exact TriangleRegions.Values.product_excluded h m

open TriangleRegions.Small TriangleRegions.Small.Point in
theorem product_images {z : Point} (p : z.pos) (a : z.A < 1) (b : z.B < 1)
    (h : z.ρ = 1) : ¬z.inS ∧ z.inA ∧ z.swap.inA := by
  exact TriangleRegions.Small.Point.product_images p a b h

open TriangleRegions.Small in
theorem contraction_pair (s : ℝ) : (0 < s ∧ s < 1) ↔ small s ∧ large s := by
  exact TriangleRegions.Small.contraction_pair s

open TriangleRegions.Small TriangleRegions.Small.Input in
theorem singleton_section {p : Input} (h : p.valid) :
    ∃ g : Point → Input, g p.aboveS = p ∧ ContinuousAt g p.aboveS ∧
      ∀ᶠ d in 𝓝 p.aboveS, (g d).valid ∧ (g d).aboveS = d := by
  exact TriangleRegions.Small.Input.valid.sectionS h

open TriangleRegions.Small TriangleRegions.Small.Input in
theorem large_section {p : Input} (h : p.valid) :
    ∃ g : Point → Input, g p.aboveA = p ∧ ContinuousAt g p.aboveA ∧
      ∀ᶠ d in 𝓝 p.aboveA, (g d).valid ∧ (g d).aboveA = d := by
  exact TriangleRegions.Small.Input.valid.sectionA h

theorem rival_frontier {E : Type} [TopologicalSpace E] (e : E) (p : Params) (h : p.valid .allowed)
    (T : Set (E × Values)) (mix : ∀ z ∈ T, z.2.ratios.mixed) :
    boundary (fun z : E × Params => z.2.valid .allowed)
      (fun z => (z.1,z.2.observe) ∉ T) (e,p) ↔ (e,p.observe) ∈ frontier T := by
  exact TriangleRegions.rival_frontier e p h T mix

open TriangleRegions.Profile in
theorem unbounded_frontier {E : Type} [TopologicalSpace E] (Y Z : E → Set Weight)
    (y : ∀ e, ∀ w ∈ Y e, w.positive) (z : ∀ e, ∀ w ∈ Z e, w.positive)
    (e : E) (p : Params) (h : p.valid .allowed) :
    boundary (fun q : E × Params => q.2.valid .allowed) (identifiableAt Y Z) (e,p) ↔
      (e,p.observe) ∈ frontier {q : E × Values | contest Y Z q.1 q.2} := by
  exact TriangleRegions.Profile.unbounded_frontier Y Z y z e p h

open TriangleRegions.Small in
theorem singleton_context {E : Type} [TopologicalSpace E] (e : E) (p : Input) (h : p.valid)
    (T : Set (E × Point)) :
    boundary (fun z : E × Input => z.2.valid)
      (fun z => (z.1,z.2.aboveS) ∉ T) (e,p) ↔ (e,p.aboveS) ∈ frontier T := by
  exact TriangleRegions.Small.aboveS_frontier e p h T

open TriangleRegions.Small in
theorem large_context {E : Type} [TopologicalSpace E] (e : E) (p : Input) (h : p.valid)
    (T : Set (E × Point)) :
    boundary (fun z : E × Input => z.2.valid)
      (fun z => (z.1,z.2.aboveA) ∉ T) (e,p) ↔ (e,p.aboveA) ∈ frontier T := by
  exact TriangleRegions.Small.aboveA_frontier e p h T

open TriangleRegions.Small in
theorem stem_context {E : Type} [TopologicalSpace E] (e : E) (c : Cycle) (p : ℝ)
    (h : c.valid .allowed) (a : 0 < p) (b : p < 1)
    (G : Cycle → ℝ) (g : 0 < G c) (s : Continuous G) (T : Set (E × ℝ)) :
    boundary (fun z : E × Cycle × ℝ => z.2.1.valid .allowed ∧ 0 < z.2.2 ∧ z.2.2 < 1)
      (fun z => (z.1,z.2.2 * G z.2.1) ∉ T) (e,c,p) ↔ (e,p * G c) ∈ frontier T := by
  exact TriangleRegions.Small.stem_frontier e c p h a b G g s T

end TriangleRegionsChallenge
