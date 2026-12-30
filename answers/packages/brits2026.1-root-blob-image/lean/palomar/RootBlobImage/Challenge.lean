module

public import RootBlobImage.Defs
public import RootBlobImage.GraphDefs
public import RootBlobImage.ContinuousDefs
public import RootBlobImage.SemidirectedDefs
public import RootBlobImage.PathDefs
public import RootBlobImage.PortDefs
public import RootBlobImage.ResponseDefs
public import RootBlobImage.RouteRateDefs
public import RootBlobImage.BranchDefs
public import RootBlobImage.CutGraphDefs
public import RootBlobImage.OpenDefs
public import RootBlobImage.StepDefs

@[expose] public section
namespace RootBlobImageChallenge
open RootBlobImage

theorem root_reachability_iff (e : RootEdge) : RootReachable e ↔ e = .uv := by
  sorry

theorem center_is_arbitrary (e : Channel) : mul e ⟨1,1,1⟩ = e := by
  sorry

theorem network_depends_only_on_center (a b c d : Channel) (n : Blob)
    (rU rV : Channel) (h : mul rU rV = mul n.rootU n.rootV)
    (i j k l : State) :
    network a b c d {n with rootU := rU, rootV := rV} i j k l =
      network a b c d n i j k l := by
  sorry

theorem network_reduction (a b c d : Channel) (n : Blob) (i j k l : State) :
    network a b c d n i j k l = quartet a b c d (effective n) i j k l := by
  sorry

theorem kernel_sum (a : Channel) : p0 a + p1 a + p2 a + p3 a = 1 := by
  sorry

theorem mul_strict {a b : Channel} (ha : Admissible a) (hb : Admissible b) :
    Strict (mul a b) := by
  sorry

theorem semi_effective_strict {b : Blob} (h : SemiValid b) : Strict (effective b) := by
  sorry

theorem lift_valid {a : Channel} (h : Strict a) : Valid (lift a) := by
  sorry

theorem lift_effective {a : Channel} (h : Strict a) : effective (lift a) = a := by
  sorry

theorem scalar_ratio (a b c d e : ℝ) :
    (a*c*e)*(b*d*e) = (a*b)*(c*d)*e^2 := by
  sorry

theorem internal_unique
    {a b c d e A B C D E : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hE : Admissible E)
    (h : ∀ i j k l, quartet a b c d e i j k l = quartet A B C D E i j k l) : e = E := by
  sorry

theorem semi_effective_image_iff (f : Family) {a : Channel} (hf : InFamily f a) :
    (∃ b : Blob, SemiValid b ∧ SemiFamily f b ∧ effective b = a) ↔ Strict a := by
  sorry

theorem semi_quartet_image_iff (f : Family)
    {a b c d e : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hf : InFamily f e) :
    (∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧ SemiFamily f n ∧
      (∀ i j k l, quartet a b c d e i j k l = network A B C D n i j k l)) ↔
      Strict e := by
  sorry

theorem jc_all_realized {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ b : Blob, Valid b ∧ HasFamily .JC b ∧ effective b = jc t := by
  sorry

theorem semi_effective_rate_strict (b : Blob) (hv : SemiValid b)
    (hc : SemiRateBlob b) : RateInterior (effective b) := by
  sorry

theorem rateLift_valid {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) (hr : RateInterior a) : Valid (rateLift a) := by
  sorry

theorem rateLift_compatible {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) (hr : RateInterior a) : RateBlob (rateLift a) := by
  sorry

theorem rateLift_effective {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) (hr : RateInterior a) : effective (rateLift a) = a := by
  sorry

theorem semi_continuous_image_iff {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) :
    (∃ b : Blob, SemiValid b ∧ SemiFamily .K2P b ∧ SemiRateBlob b ∧ effective b = a) ↔
      RateInterior a := by
  sorry

theorem semi_continuous_quartet_image_iff
    {a b c d e : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hf : InFamily .K2P e) :
    (∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧ SemiFamily .K2P n ∧ SemiRateBlob n ∧
      (∀ i j k l, quartet a b c d e i j k l = network A B C D n i j k l)) ↔
      RateInterior e := by
  sorry

theorem boundary_admissible : Admissible boundary := by
  sorry

theorem boundary_not_product :
    ¬ ∃ a b : Channel, Admissible a ∧ Admissible b ∧ mul a b = boundary := by
  sorry

theorem semi_boundary_not_network
    {a b c d : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d) :
    ¬ ∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧
      (∀ i j k l, quartet a b c d boundary i j k l = network A B C D n i j k l) := by
  sorry

theorem continuous_boundary_strict : Strict continuousBoundary := by
  sorry

theorem continuous_boundary_valid : ContinuousK2P continuousBoundary := by
  sorry

theorem semi_continuous_boundary_not_network
    {a b c d : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d) :
    ¬ ∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧ SemiRateBlob n ∧
      (∀ i j k l,
        quartet a b c d continuousBoundary i j k l = network A B C D n i j k l) := by
  sorry

theorem path_coefficient_gap {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (bound : ℕ)
    (hw : ∀ i, 0 ≤ weight i) (hs : Finset.univ.sum weight = 1)
    (hbound : ∀ i, length i ≤ bound) {a : Channel} (ha : Strict a) :
    0 < pathCoefficient weight length (pathTime a bound) ∧
    1 - margin a < pathCoefficient weight length (pathTime a bound) := by
  sorry

theorem path_mixture_factor {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (t : ℝ) (b : Channel) :
    pathMixture weight length t b = mul b (jc (pathCoefficient weight length t)) := by
  sorry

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
  sorry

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
  sorry

theorem jc_marginal {ι : Type*} [Fintype ι] (weight q : ι → ℝ)
    (hs : Finset.univ.sum weight = 1) (g : Fin 4 → Fin 4 → ℝ) :
    ∑ i, weight i * jcResponse (q i) g = jcResponse (∑ i, weight i * q i) g := by
  sorry

theorem jc_glue {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (bound : ℕ)
    (hw : ∀ i, 0 < weight i) (hs : Finset.univ.sum weight = 1)
    (hlen : ∀ i, 1 ≤ length i) (hbound : ∀ i, length i ≤ bound)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (g : Fin 4 → Fin 4 → ℝ) :
    ∑ i, weight i * jcResponse ((pathAmplifier (jc q) weight length bound).x *
      pathTime (jc q) bound ^ length i) g = jcResponse q g := by
  sorry

theorem port_orientation {V : Type*} [Fintype V] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) : oriented G u v a b := by
  sorry

theorem switching_tree {V : Type*} [Fintype V] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) :
    ∃ z, ∀ S : V → V → Prop, Chooses G S → spans G S z := by
  sorry

theorem graph_tree {V : Type*} [Fintype V] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) (S : V → V → Prop) (hS : Chooses G S) :
    (cutGraph G S).IsTree := by
  sorry

theorem graph_paths {V I : Type*} [Fintype V] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) (S : I → V → V → Prop) (hS : ∀ i, Chooses G (S i)) :
    ∃! paths, traces H S paths := by
  sorry

theorem transition_product (a b : Channel) (x y : State) :
    ∑ z, transition a x z * transition b z y = transition (mul a b) x y := by
  sorry

theorem serial_product {E : Type*} (c : E → Channel) (r : Channel) (path : List E)
    (x y : State) : passage c r path x y = transition (serial c r path) x y := by
  sorry

theorem collapse {I E : Type*} [Fintype I] (R : RouteData I E) (c : Assignment E)
    (g : State → State → ℝ) :
    observable R c g = attach (combined R c) g := by
  sorry

theorem mean_strict {I : Type*} [Fintype I] (w : I → ℝ)
    (h : ∀ i, 0 < w i) (hw : ∑ i, w i = 1) (s : I → Channel)
    (hs : ∀ i, Strict (s i)) : Strict (bary w s) := by
  sorry

theorem combined_strict {I E : Type*} [Fintype I] (R : RouteData I E)
    (c : Assignment E) (f : Family) (h : legal f c) :
    Strict (combined R c) ∧ InFamily f (combined R c) := by
  sorry

theorem serial_uniform {E : Type*} (t : ℝ) (p : List E) :
    serial (fun _ => jc t) (jc t) p = jc (t ^ (p.length + 1)) := by
  sorry

theorem route_image {I E : Type*} [Fintype I] (R : RouteData I E)
    (f : Family) (a : Channel) :
    (∃ c, legal f c ∧ combined R c = a) ↔ Strict a ∧ InFamily f a := by
  sorry

theorem response_image {I E : Type*} [Fintype I] (R : RouteData I E)
    (f : Family) (P : (State → State → ℝ) → ℝ) :
    (∃ c, legal f c ∧ observable R c = P) ↔
    ∃ a, Strict a ∧ InFamily f a ∧ attach a = P := by
  sorry

theorem jc_suppression {I E : Type*} [Fintype I] (R : RouteData I E)
    (P : (State → State → ℝ) → ℝ) :
    (∃ c, legal .JC c ∧ observable R c = P) ↔
    ∃ a, accepted .JC a ∧ attach a = P := by
  sorry

theorem graph_image {V I : Type*} [Fintype V] [Fintype I] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) (S : I → V → V → Prop) (hS : ∀ i, Chooses G (S i))
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (f : Family) (P : (State → State → ℝ) → ℝ) :
    cutLaw H S w f P ↔ ∃ e, Strict e ∧ InFamily f e ∧ attach e = P := by
  sorry

theorem graph_jc {V I : Type*} [Fintype V] [Fintype I] (G : Region V) (u v a b : V)
    (H : TwoPorts G u v a b) (S : I → V → V → Prop) (hS : ∀ i, Chooses G (S i))
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (P : (State → State → ℝ) → ℝ) :
    cutLaw H S w .JC P ↔ ∃ e, accepted .JC e ∧ attach e = P := by
  sorry

theorem gap_identity {I : Type*} [Fintype I] (w : I → ℝ) (s : I → Channel)
    (hw : ∑ i, w i = 1) :
    squareGap (bary w s) =
      ∑ i, w i * (squareGap (s i) + ((s i).x - (bary w s).x)^2) := by
  sorry

theorem gap_condition {I E : Type*} [Fintype I] (R : RouteData I E)
    (c : Assignment E) (hc : k2Legal c) :
    RateCompatible (combined R c) ∧ (RateInterior (combined R c) ∨ levelLengths R) := by
  sorry

theorem k2_face_lift {I E : Type*} [Fintype I] (R : RouteData I E)
    (h : levelLengths R) (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
    ∃ c, k2Legal c ∧ combined R c = face u := by
  sorry

theorem k2_open_lift {I E : Type*} [Fintype I] (R : RouteData I E)
    (a : Channel) (ha : accepted .K2P a) (hi : RateInterior a) :
    ∃ c, k2Legal c ∧ combined R c = a := by
  sorry

theorem k2_route_image {I E : Type*} [Fintype I] (R : RouteData I E) (a : Channel) :
    (∃ c, k2Legal c ∧ combined R c = a) ↔
    accepted .K2P a ∧ RateCompatible a ∧ (RateInterior a ∨ levelLengths R) := by
  sorry

theorem k3_rate_image_iff (a : Channel) :
    (∃ b : Blob, SemiValid b ∧ K3Edges b ∧ effective b = a) ↔ Strict a := by
  sorry

theorem k3_binary_image {I J : Type*} [Fintype I] [Fintype J] (L : Branch I) (R : Branch J)
    (e : Channel) :
    (∃ p t : ℝ, ∃ a b : Channel, 0 < p ∧ p < 1 ∧ 0 < t ∧ t < 1 ∧
      Admissible a ∧ K3Rates a ∧ Admissible b ∧ K3Rates b ∧ binaryMean L R p t a b = e) ↔
    Strict e := by
  sorry

theorem joint_factor {X : Type*} [Fintype X] [Nonempty X]
    (G : Set (Equiv.Perm X)) (J : X → X → ℝ) (h : PositiveJoint G J) :
    ∃ μ M, PositiveLaw G μ ∧ OpenKernel G M ∧ ∀ x y, μ x * M x y = J x y := by
  sorry

theorem refresh_open {X : Type*} [Fintype X] [DecidableEq X]
    (G : Set (Equiv.Perm X)) (μ : X → ℝ) (h : PositiveLaw G μ)
    (t : ℝ) (hp : 0 < t) (hu : t < 1) : OpenKernel G (refresh μ t) := by
  sorry

theorem refresh_balance {X : Type*} [DecidableEq X]
    (μ : X → ℝ) (t : ℝ) (x y : X) :
    μ x * refresh μ t x y = μ y * refresh μ t y x := by
  sorry

theorem refresh_product {X : Type*} [Fintype X] [DecidableEq X]
    (μ : X → ℝ) (h : ∑ z, μ z = 1) (s t : ℝ) (x y : X) :
    composeK (refresh μ s) (refresh μ t) x y = refresh μ (s*t) x y := by
  sorry

theorem equivariant_lift {I X : Type*} [Fintype I] [Fintype X] [Nonempty X] [DecidableEq X]
    (G : Set (Equiv.Perm X)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (d : I → ℕ) (J : X → X → ℝ) (h : PositiveJoint G J) :
    ∃ μ t B, PositiveLaw G μ ∧ 0 < t ∧ t < 1 ∧ OpenKernel G (refresh μ t) ∧
      OpenKernel G B ∧ ∀ x y, outletLaw w d μ t B x y = J x y := by
  sorry

theorem fork_joint {I X : Type*} [Fintype I] [Fintype X] [Nonempty X]
    (G : Set (Equiv.Perm X)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (p : I → X → ℝ) (A B : I → X → X → ℝ)
    (hp : ∀ i, PositiveLaw G (p i)) (ha : ∀ i, OpenKernel G (A i))
    (hb : ∀ i, OpenKernel G (B i)) :
    PositiveJoint G (fun x y => ∑ i, w i * ∑ z, p i z * A i z x * B i z y) := by
  sorry

theorem step_obstruction (a b : Channel) (h : NonidentityKernel a) (k : NonidentityKernel b) : mul a b ≠ boundary := by
  sorry

theorem step_factor (n : Blob) (h : StepBlob n) :
    ∃ b, NonidentityKernel b ∧ effective n = mul n.outL b := by
  sorry

theorem step_quartet_exclusion (a b c d : Channel)
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d) :
    ¬ ∃ A B C D : Channel, ∃ n : Blob, StepBlob n ∧
      (∀ i j k l, quartet a b c d boundary i j k l = network A B C D n i j k l) := by
  sorry

end RootBlobImageChallenge
