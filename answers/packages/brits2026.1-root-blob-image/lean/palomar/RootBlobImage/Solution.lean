import RootBlobImage.Main

namespace RootBlobImageChallenge
open RootBlobImage

theorem root_reachability_iff (e : RootEdge) : RootReachable e ↔ e = .uv := by
  exact RootBlobImage.root_reachability_iff e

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

theorem semi_effective_image_iff (f : Family) {a : Channel} (hf : InFamily f a) :
    (∃ b : Blob, SemiValid b ∧ SemiFamily f b ∧ effective b = a) ↔ Strict a := by
  exact RootBlobImage.semi_effective_image_iff f hf

theorem network_reduction (a b c d : Channel) (n : Blob) (i j k l : State) :
    network a b c d n i j k l = quartet a b c d (effective n) i j k l := by
  exact RootBlobImage.network_reduction a b c d n i j k l

theorem scalar_ratio (a b c d e : ℝ) :
    (a*c*e)*(b*d*e) = (a*b)*(c*d)*e^2 := by
  exact RootBlobImage.scalar_ratio a b c d e

theorem internal_unique
    {a b c d e A B C D E : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hE : Admissible E)
    (h : ∀ i j k l, quartet a b c d e i j k l = quartet A B C D E i j k l) : e = E := by
  exact RootBlobImage.internal_unique ha hb hc hd he hE h

theorem semi_quartet_image_iff (f : Family)
    {a b c d e : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hf : InFamily f e) :
    (∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧ SemiFamily f n ∧
      (∀ i j k l, quartet a b c d e i j k l = network A B C D n i j k l)) ↔
      Strict e := by
  exact RootBlobImage.semi_quartet_image_iff f ha hb hc hd he hf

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

theorem jc_all_realized {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ b : Blob, Valid b ∧ HasFamily .JC b ∧ effective b = jc t := by
  exact RootBlobImage.jc_all_realized ht0 ht1

theorem semi_effective_rate_strict (b : Blob) (hv : SemiValid b)
    (hc : SemiRateBlob b) : RateInterior (effective b) := by
  exact RootBlobImage.semi_effective_rate_strict b hv hc

theorem continuous_boundary_strict : Strict continuousBoundary := by
  exact RootBlobImage.continuous_boundary_strict

theorem continuous_boundary_valid : ContinuousK2P continuousBoundary := by
  exact RootBlobImage.continuous_boundary_valid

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

theorem semi_continuous_boundary_not_network
    {a b c d : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d) :
    ¬ ∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧ SemiRateBlob n ∧
      (∀ i j k l,
        quartet a b c d continuousBoundary i j k l = network A B C D n i j k l) := by
  exact RootBlobImage.semi_continuous_boundary_not_network ha hb hc hd

theorem center_is_arbitrary (e : Channel) : mul e ⟨1,1,1⟩ = e := by
  exact RootBlobImage.center_is_arbitrary e

theorem network_depends_only_on_center (a b c d : Channel) (n : Blob)
    (rU rV : Channel) (h : mul rU rV = mul n.rootU n.rootV)
    (i j k l : State) :
    network a b c d {n with rootU := rU, rootV := rV} i j k l =
      network a b c d n i j k l := by
  exact RootBlobImage.network_depends_only_on_center a b c d n rU rV h i j k l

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

theorem k3_rate_image_iff (a : Channel) :
    (∃ b : Blob, SemiValid b ∧ K3Edges b ∧ effective b = a) ↔ Strict a := by
  exact RootBlobImage.k3_rate_image_iff a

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

end RootBlobImageChallenge
