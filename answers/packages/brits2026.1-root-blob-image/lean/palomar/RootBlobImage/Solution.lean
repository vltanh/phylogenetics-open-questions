module

public import RootBlobImage.Main
public import RootBlobImage.RouteLift
public import RootBlobImage.CutGraph
public import RootBlobImage.BranchImage
public import RootBlobImage.OpenLift
public import RootBlobImage.StepImage

@[expose] public section
namespace RootBlobImageChallenge
open RootBlobImage

theorem root_reachability_iff (e : RootEdge) : RootReachable e ↔ e = .uv := by
  exact RootBlobImage.root_reachability_iff e

theorem center_is_arbitrary (e : Channel) : mul e ⟨1,1,1⟩ = e := by
  exact RootBlobImage.center_is_arbitrary e

theorem network_depends_only_on_center (a b c d : Channel) (n : Blob)
    (rU rV : Channel) (h : mul rU rV = mul n.rootU n.rootV)
    (i j k l : State) :
    network a b c d {n with rootU := rU, rootV := rV} i j k l =
      network a b c d n i j k l := by
  exact RootBlobImage.network_depends_only_on_center a b c d n rU rV h i j k l

theorem network_reduction (a b c d : Channel) (n : Blob) (i j k l : State) :
    network a b c d n i j k l = quartet a b c d (effective n) i j k l := by
  exact RootBlobImage.network_reduction a b c d n i j k l

theorem kernel_sum (a : Channel) : p0 a + p1 a + p2 a + p3 a = 1 := by
  exact RootBlobImage.kernel_sum a

theorem mul_strict {a b : Channel} (ha : Admissible a) (hb : Admissible b) :
    Strict (mul a b) := by
  exact RootBlobImage.mul_strict ha hb

theorem semi_effective_strict {b : Blob} (h : SemiValid b) : Strict (effective b) := by
  exact RootBlobImage.semi_effective_strict h

theorem lift_valid {a : Channel} (h : Strict a) : Valid (lift a) := by
  exact RootBlobImage.lift_valid h

theorem lift_effective {a : Channel} (h : Strict a) : effective (lift a) = a := by
  exact RootBlobImage.lift_effective h

theorem scalar_ratio (a b c d e : ℝ) :
    (a*c*e)*(b*d*e) = (a*b)*(c*d)*e^2 := by
  exact RootBlobImage.scalar_ratio a b c d e

theorem internal_unique
    {a b c d e A B C D E : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hE : Admissible E)
    (h : ∀ i j k l, quartet a b c d e i j k l = quartet A B C D E i j k l) : e = E := by
  exact RootBlobImage.internal_unique ha hb hc hd he hE h

theorem semi_effective_image_iff (f : Family) {a : Channel} (hf : InFamily f a) :
    (∃ b : Blob, SemiValid b ∧ SemiFamily f b ∧ effective b = a) ↔ Strict a := by
  exact RootBlobImage.semi_effective_image_iff f hf

theorem semi_quartet_image_iff (f : Family)
    {a b c d e : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hf : InFamily f e) :
    (∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧ SemiFamily f n ∧
      (∀ i j k l, quartet a b c d e i j k l = network A B C D n i j k l)) ↔
      Strict e := by
  exact RootBlobImage.semi_quartet_image_iff f ha hb hc hd he hf

theorem jc_all_realized {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ b : Blob, Valid b ∧ HasFamily .JC b ∧ effective b = jc t := by
  exact RootBlobImage.jc_all_realized ht0 ht1

theorem semi_effective_rate_strict (b : Blob) (hv : SemiValid b)
    (hc : SemiRateBlob b) : RateInterior (effective b) := by
  exact RootBlobImage.semi_effective_rate_strict b hv hc

theorem rateLift_valid {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) (hr : RateInterior a) : Valid (rateLift a) := by
  exact RootBlobImage.rateLift_valid ha hf hr

theorem rateLift_compatible {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) (hr : RateInterior a) : RateBlob (rateLift a) := by
  exact RootBlobImage.rateLift_compatible ha hf hr

theorem rateLift_effective {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) (hr : RateInterior a) : effective (rateLift a) = a := by
  exact RootBlobImage.rateLift_effective ha hf hr

theorem semi_continuous_image_iff {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) :
    (∃ b : Blob, SemiValid b ∧ SemiFamily .K2P b ∧ SemiRateBlob b ∧ effective b = a) ↔
      RateInterior a := by
  exact RootBlobImage.semi_continuous_image_iff ha hf

theorem semi_continuous_quartet_image_iff
    {a b c d e : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hf : InFamily .K2P e) :
    (∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧ SemiFamily .K2P n ∧ SemiRateBlob n ∧
      (∀ i j k l, quartet a b c d e i j k l = network A B C D n i j k l)) ↔
      RateInterior e := by
  exact RootBlobImage.semi_continuous_quartet_image_iff ha hb hc hd he hf

theorem boundary_admissible : Admissible boundary := by
  exact RootBlobImage.boundary_admissible

theorem boundary_not_product :
    ¬ ∃ a b : Channel, Admissible a ∧ Admissible b ∧ mul a b = boundary := by
  exact RootBlobImage.boundary_not_product

theorem semi_boundary_not_network
    {a b c d : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d) :
    ¬ ∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧
      (∀ i j k l, quartet a b c d boundary i j k l = network A B C D n i j k l) := by
  exact RootBlobImage.semi_boundary_not_network ha hb hc hd

theorem continuous_boundary_strict : Strict continuousBoundary := by
  exact RootBlobImage.continuous_boundary_strict

theorem continuous_boundary_valid : ContinuousK2P continuousBoundary := by
  exact RootBlobImage.continuous_boundary_valid

theorem semi_continuous_boundary_not_network
    {a b c d : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d) :
    ¬ ∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧ SemiRateBlob n ∧
      (∀ i j k l,
        quartet a b c d continuousBoundary i j k l = network A B C D n i j k l) := by
  exact RootBlobImage.semi_continuous_boundary_not_network ha hb hc hd

theorem path_coefficient_gap {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (bound : ℕ)
    (hw : ∀ i, 0 ≤ weight i) (hs : Finset.univ.sum weight = 1)
    (hbound : ∀ i, length i ≤ bound) {a : Channel} (ha : Strict a) :
    0 < pathCoefficient weight length (pathTime a bound) ∧
    1 - margin a < pathCoefficient weight length (pathTime a bound) := by
  exact RootBlobImage.path_coefficient_gap weight length bound hw hs hbound ha

theorem path_mixture_factor {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (t : ℝ) (b : Channel) :
    pathMixture weight length t b = mul b (jc (pathCoefficient weight length t)) := by
  exact RootBlobImage.path_mixture_factor weight length t b

theorem path_lift {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (bound : ℕ)
    (hw : ∀ i, 0 < weight i) (hs : Finset.univ.sum weight = 1)
    (hlen : ∀ i, 1 ≤ length i) (hbound : ∀ i, length i ≤ bound)
    {a : Channel} (ha : Strict a) (f : Family) (hf : InFamily f a) :
    0 < pathTime a bound ∧ pathTime a bound < 1 ∧
    Strict (pathAmplifier a weight length bound) ∧
    InFamily f (pathAmplifier a weight length bound) ∧
    (∀ i, Strict (jc (pathTime a bound ^ length i))) ∧
    pathMixture weight length (pathTime a bound)
      (pathAmplifier a weight length bound) = a := by
  exact RootBlobImage.path_lift weight length bound hw hs hlen hbound ha f hf

theorem jc_path_lift {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (bound : ℕ)
    (hw : ∀ i, 0 < weight i) (hs : Finset.univ.sum weight = 1)
    (hlen : ∀ i, 1 ≤ length i) (hbound : ∀ i, length i ≤ bound)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < pathTime (jc q) bound ∧ pathTime (jc q) bound < 1 ∧
    Strict (pathAmplifier (jc q) weight length bound) ∧
    InFamily .JC (pathAmplifier (jc q) weight length bound) ∧
    (∀ i, Strict (jc (pathTime (jc q) bound ^ length i))) ∧
    pathMixture weight length (pathTime (jc q) bound)
      (pathAmplifier (jc q) weight length bound) = jc q := by
  exact RootBlobImage.jc_path_lift weight length bound hw hs hlen hbound hq0 hq1

theorem jc_marginal {ι : Type*} [Fintype ι] (weight q : ι → ℝ)
    (hs : Finset.univ.sum weight = 1) (g : Fin 4 → Fin 4 → ℝ) :
    ∑ i, weight i * jcResponse (q i) g = jcResponse (∑ i, weight i * q i) g := by
  exact RootBlobImage.jc_marginal weight q hs g

theorem jc_glue {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (bound : ℕ)
    (hw : ∀ i, 0 < weight i) (hs : Finset.univ.sum weight = 1)
    (hlen : ∀ i, 1 ≤ length i) (hbound : ∀ i, length i ≤ bound)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (g : Fin 4 → Fin 4 → ℝ) :
    ∑ i, weight i * jcResponse ((pathAmplifier (jc q) weight length bound).x *
      pathTime (jc q) bound ^ length i) g = jcResponse q g := by
  exact RootBlobImage.jc_glue weight length bound hw hs hlen hbound hq0 hq1 g

theorem port_orientation {V : Type*} [Fintype V] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) : oriented G u v a b := by
  exact RootBlobImage.port_orientation G u v a b H

theorem switching_tree {V : Type*} [Fintype V] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) :
    ∃ z, ∀ S : V → V → Prop, Chooses G S → spans G S z := by
  exact RootBlobImage.switching_tree G u v a b H

theorem graph_tree {V : Type*} [Fintype V] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) (S : V → V → Prop) (hS : Chooses G S) :
    (cutGraph G S).IsTree := by
  exact RootBlobImage.graph_tree G u v a b H S hS

theorem graph_paths {V I : Type*} [Fintype V] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) (S : I → V → V → Prop) (hS : ∀ i, Chooses G (S i)) :
    ∃! paths, traces H S paths := by
  exact RootBlobImage.graph_paths G u v a b H S hS

theorem transition_product (a b : Channel) (x y : State) :
    ∑ z, transition a x z * transition b z y = transition (mul a b) x y := by
  exact RootBlobImage.transition_product a b x y

theorem serial_product {E : Type*} (c : E → Channel) (r : Channel) (path : List E)
    (x y : State) : passage c r path x y = transition (serial c r path) x y := by
  exact RootBlobImage.serial_product c r path x y

theorem collapse {I E : Type*} [Fintype I] (R : RouteData I E) (c : Assignment E)
    (g : State → State → ℝ) :
    observable R c g = attach (combined R c) g := by
  exact RootBlobImage.collapse R c g

theorem mean_strict {I : Type*} [Fintype I] (w : I → ℝ)
    (h : ∀ i, 0 < w i) (hw : ∑ i, w i = 1) (s : I → Channel)
    (hs : ∀ i, Strict (s i)) : Strict (bary w s) := by
  exact RootBlobImage.mean_strict w h hw s hs

theorem combined_strict {I E : Type*} [Fintype I] (R : RouteData I E)
    (c : Assignment E) (f : Family) (h : legal f c) :
    Strict (combined R c) ∧ InFamily f (combined R c) := by
  exact RootBlobImage.combined_strict R c f h

theorem serial_uniform {E : Type*} (t : ℝ) (p : List E) :
    serial (fun _ => jc t) (jc t) p = jc (t ^ (p.length + 1)) := by
  exact RootBlobImage.serial_uniform t p

theorem route_image {I E : Type*} [Fintype I] (R : RouteData I E)
    (f : Family) (a : Channel) :
    (∃ c, legal f c ∧ combined R c = a) ↔ Strict a ∧ InFamily f a := by
  exact RootBlobImage.route_image R f a

theorem response_image {I E : Type*} [Fintype I] (R : RouteData I E)
    (f : Family) (P : (State → State → ℝ) → ℝ) :
    (∃ c, legal f c ∧ observable R c = P) ↔
    ∃ a, Strict a ∧ InFamily f a ∧ attach a = P := by
  exact RootBlobImage.response_image R f P

theorem jc_suppression {I E : Type*} [Fintype I] (R : RouteData I E)
    (P : (State → State → ℝ) → ℝ) :
    (∃ c, legal .JC c ∧ observable R c = P) ↔
    ∃ a, accepted .JC a ∧ attach a = P := by
  exact RootBlobImage.jc_suppression R P

theorem graph_image {V I : Type*} [Fintype V] [Fintype I] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) (S : I → V → V → Prop) (hS : ∀ i, Chooses G (S i))
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (f : Family) (P : (State → State → ℝ) → ℝ) :
    cutLaw H S w f P ↔ ∃ e, Strict e ∧ InFamily f e ∧ attach e = P := by
  exact RootBlobImage.graph_image G u v a b H S hS w hw hs f P

theorem graph_jc {V I : Type*} [Fintype V] [Fintype I] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) (S : I → V → V → Prop) (hS : ∀ i, Chooses G (S i))
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (P : (State → State → ℝ) → ℝ) :
    cutLaw H S w .JC P ↔ ∃ e, accepted .JC e ∧ attach e = P := by
  exact RootBlobImage.graph_jc G u v a b H S hS w hw hs P

theorem gap_identity {I : Type*} [Fintype I] (w : I → ℝ) (s : I → Channel)
    (hw : ∑ i, w i = 1) :
    squareGap (bary w s) =
      ∑ i, w i * (squareGap (s i) + ((s i).x - (bary w s).x)^2) := by
  exact RootBlobImage.gap_identity w s hw

theorem gap_condition {I E : Type*} [Fintype I] (R : RouteData I E)
    (c : Assignment E) (hc : k2Legal c) :
    RateCompatible (combined R c) ∧ (RateInterior (combined R c) ∨ levelLengths R) := by
  exact RootBlobImage.gap_condition R c hc

theorem k2_face_lift {I E : Type*} [Fintype I] (R : RouteData I E)
    (h : levelLengths R) (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
    ∃ c, k2Legal c ∧ combined R c = face u := by
  exact RootBlobImage.k2_face_lift R h u hu hu'

theorem k2_open_lift {I E : Type*} [Fintype I] (R : RouteData I E)
    (a : Channel) (ha : accepted .K2P a) (hi : RateInterior a) :
    ∃ c, k2Legal c ∧ combined R c = a := by
  exact RootBlobImage.k2_open_lift R a ha hi

theorem k2_route_image {I E : Type*} [Fintype I] (R : RouteData I E) (a : Channel) :
    (∃ c, k2Legal c ∧ combined R c = a) ↔
    accepted .K2P a ∧ RateCompatible a ∧ (RateInterior a ∨ levelLengths R) := by
  exact RootBlobImage.k2_route_image R a

theorem k3_rate_image_iff (a : Channel) :
    (∃ b : Blob, SemiValid b ∧ K3Edges b ∧ effective b = a) ↔ Strict a := by
  exact RootBlobImage.k3_rate_image_iff a

theorem k3_binary_image {I J : Type*} [Fintype I] [Fintype J] (L : Branch I) (R : Branch J)
    (e : Channel) :
    (∃ p t : ℝ, ∃ a b : Channel, 0 < p ∧ p < 1 ∧ 0 < t ∧ t < 1 ∧
      Admissible a ∧ K3Rates a ∧ Admissible b ∧ K3Rates b ∧ binaryMean L R p t a b = e) ↔
    Strict e := by
  exact RootBlobImage.k3_binary_image L R e

theorem joint_factor {X : Type*} [Fintype X] [Nonempty X]
    (G : Set (Equiv.Perm X)) (J : X → X → ℝ) (h : PositiveJoint G J) :
    ∃ μ M, PositiveLaw G μ ∧ OpenKernel G M ∧ ∀ x y, μ x * M x y = J x y := by
  exact RootBlobImage.joint_factor G J h

theorem refresh_open {X : Type*} [Fintype X] [DecidableEq X]
    (G : Set (Equiv.Perm X)) (μ : X → ℝ) (h : PositiveLaw G μ)
    (t : ℝ) (hp : 0 < t) (hu : t < 1) : OpenKernel G (refresh μ t) := by
  exact RootBlobImage.refresh_open G μ h t hp hu

theorem refresh_balance {X : Type*} [DecidableEq X]
    (μ : X → ℝ) (t : ℝ) (x y : X) :
    μ x * refresh μ t x y = μ y * refresh μ t y x := by
  exact RootBlobImage.refresh_balance μ t x y

theorem refresh_product {X : Type*} [Fintype X] [DecidableEq X]
    (μ : X → ℝ) (h : ∑ z, μ z = 1) (s t : ℝ) (x y : X) :
    composeK (refresh μ s) (refresh μ t) x y = refresh μ (s*t) x y := by
  exact RootBlobImage.refresh_product μ h s t x y

theorem equivariant_lift {I X : Type*} [Fintype I] [Fintype X] [Nonempty X] [DecidableEq X]
    (G : Set (Equiv.Perm X)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (d : I → ℕ) (J : X → X → ℝ) (h : PositiveJoint G J) :
    ∃ μ t B, PositiveLaw G μ ∧ 0 < t ∧ t < 1 ∧ OpenKernel G (refresh μ t) ∧
      OpenKernel G B ∧ ∀ x y, outletLaw w d μ t B x y = J x y := by
  exact RootBlobImage.equivariant_lift G w hw hs d J h

theorem fork_joint {I X : Type*} [Fintype I] [Fintype X] [Nonempty X]
    (G : Set (Equiv.Perm X)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (p : I → X → ℝ) (A B : I → X → X → ℝ)
    (hp : ∀ i, PositiveLaw G (p i)) (ha : ∀ i, OpenKernel G (A i))
    (hb : ∀ i, OpenKernel G (B i)) :
    PositiveJoint G (fun x y => ∑ i, w i * ∑ z, p i z * A i z x * B i z y) := by
  exact RootBlobImage.fork_joint G w hw hs p A B hp ha hb

theorem step_obstruction (a b : Channel) (h : NonidentityKernel a) (k : NonidentityKernel b) : mul a b ≠ boundary := by
  exact RootBlobImage.step_obstruction a b h k

theorem step_factor (n : Blob) (h : StepBlob n) :
    ∃ b, NonidentityKernel b ∧ effective n = mul n.outL b := by
  exact RootBlobImage.step_factor n h

theorem step_quartet_exclusion (a b c d : Channel)
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d) :
    ¬ ∃ A B C D : Channel, ∃ n : Blob, StepBlob n ∧
      (∀ i j k l, quartet a b c d boundary i j k l = network A B C D n i j k l) := by
  exact RootBlobImage.step_quartet_exclusion a b c d ha hb hc hd

end RootBlobImageChallenge
