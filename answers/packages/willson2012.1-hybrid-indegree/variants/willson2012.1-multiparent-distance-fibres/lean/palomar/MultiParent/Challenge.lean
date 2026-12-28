module

public import MultiParent.BoundaryDefs
public import MultiParent.CladeDefs

@[expose] public section
namespace MultiParentChallenge
open MultiParent
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {C : Finset I}

omit [Fintype I] in
theorem sum_times_constant (s : Finset I) (p : I → ℝ) (a : ℝ) :
    (∑ i ∈ s, p i * a) = (∑ i ∈ s, p i) * a := by
  sorry

theorem sum_indicator (i : I) (a : ℝ) :
    (∑ j, if j = i then a else 0) = a := by
  sorry

theorem weighted_constant (p : I → ℝ) (hp : ∑ i, p i = 1) (a : ℝ) :
    ∑ i, p i * a = a := by
  sorry

omit [DecidableEq I] in
theorem increase_exists (p q : I → ℝ) (hs : (∑ i, p i) = ∑ i, q i)
    (hne : p ≠ q) : ∃ i, p i < q i := by
  sorry

theorem attachment_row_sum (p : I → ℝ) (hp : ∑ i, p i = 1)
    (M : AttachmentParameters I) (hd : ∀ i, M.cross i i = 0) (i : I) :
    (∑ j, p j * (attachmentData p M).anchorPair i j) =
      M.pendant i + (∑ j, p j * M.cross i j) +
        (∑ j, p j * M.pendant j) - 2 * (p i * M.pendant i) := by
  sorry

theorem scaffold_pendant_inverse (p : I → ℝ) (hp : ∑ i, p i = 1)
    (hn : ∀ i, p i ≠ 0) (M : AttachmentParameters I)
    (hd : ∀ i, M.cross i i = 0) (i : I) :
    recoverPendant p (attachmentData p M) i = M.pendant i := by
  sorry

theorem scaffold_child_inverse (p : I → ℝ) (hp : ∑ i, p i = 1)
    (hn : ∀ i, p i ≠ 0) (M : AttachmentParameters I)
    (hd : ∀ i, M.cross i i = 0) :
    recoverAttachmentChild p (attachmentData p M) = M.child := by
  sorry

theorem scaffold_identifiable (p : I → ℝ) (hp : ∑ i, p i = 1)
    (hn : ∀ i, p i ≠ 0) (M N : AttachmentParameters I)
    (hM : ∀ i, M.cross i i = 0) (hN : ∀ i, N.cross i i = 0)
    (hD : attachmentData p M = attachmentData p N) : M = N := by
  sorry

theorem decode_diagonal (p : I → ℝ) (D : AttachmentData I) (i : I) :
    (decode p D).cross i i = 0 := by
  sorry

theorem decode_anchor (p : I → ℝ) (D : AttachmentData I) :
    (attachmentData p (decode p D)).rootAnchor = D.rootAnchor := by
  sorry

theorem decode_pair (p : I → ℝ) (D : AttachmentData I)
    (hd : ∀ i, D.anchorPair i i = 0) :
    (attachmentData p (decode p D)).anchorPair = D.anchorPair := by
  sorry

theorem decode_hybrid (p : I → ℝ) (D : AttachmentData I) :
    (attachmentData p (decode p D)).rootHybrid = D.rootHybrid := by
  sorry

theorem decode_data (p : I → ℝ) (hs : ∑ i, p i = 1) (hn : ∀ i, p i ≠ 0)
    (D : AttachmentData I) (hd : ∀ i, D.anchorPair i i = 0) :
    attachmentData p (decode p D) = D := by
  sorry

theorem decode_inverse (p : I → ℝ) (hs : ∑ i, p i = 1) (hn : ∀ i, p i ≠ 0)
    (M : AttachmentParameters I) (hd : ∀ i, M.cross i i = 0) :
    M = decode p (attachmentData p M) := by
  sorry

omit [DecidableEq I] in
theorem weighted_pendant_eq (D : AttachmentData I) (p : I → ℝ)
    (hn : ∀ i, p i ≠ 0) (i : I) :
    weightedPendant D p i = p i * recoverPendant p D i := by
  sorry

theorem weighted_pendant_data (M : AttachmentParameters I) (hd : ∀ i, M.cross i i = 0)
    (p : I → ℝ) (hp : Law p) (i : I) :
    weightedPendant (attachmentData p M) p i = p i * M.pendant i := by
  sorry

theorem affine_child_data (M : AttachmentParameters I) (hd : ∀ i, M.cross i i = 0)
    (p : I → ℝ) (hp : Law p) :
    affineChild (attachmentData p M) p = M.child := by
  sorry

omit [DecidableEq I] in
theorem affine_child_eq (D : AttachmentData I) (p : I → ℝ)
    (hn : ∀ i, p i ≠ 0) : affineChild D p = recoverAttachmentChild p D := by
  sorry

theorem witness_pendant (p : I → ℝ) (M : AttachmentParameters I)
    (hd : ∀ i, M.cross i i = 0) (d : {i // i ∈ C} → ℝ) (i : {i // i ∈ C}) :
    ((witnessData p M d).basic.rootAnchor i + (witnessData p M d).anchorWitness i i -
      (witnessData p M d).rootWitness i) / 2 = M.pendant i := by
  sorry

theorem witness_observations (p q : I → ℝ) (M N : AttachmentParameters I)
    (hm : ∀ i, M.cross i i = 0) (hn : ∀ i, N.cross i i = 0)
    (d e : {i // i ∈ C} → ℝ) :
    witnessData p M d = witnessData q N e ↔
      attachmentData p M = attachmentData q N ∧
        (∀ i ∈ C, M.pendant i = N.pendant i) ∧ d = e := by
  sorry

omit [Fintype I] [DecidableEq I] in
theorem twice_bound (p x y : ℝ) (hp : 0 < p) :
    2 * (p * x) ≤ p * y ↔ 2 * x ≤ y := by
  sorry

theorem feasible_of_metric (M : AttachmentParameters I) (hM : MetricScaffold M)
    (p : I → ℝ) (hp : Law p) (C : Finset I) (b : I → ℝ)
    (hc : ∀ i ∈ C, M.pendant i = b i) :
    Feasible (attachmentData p M) C b p := by
  sorry

theorem metric_of_feasible (M : AttachmentParameters I) (hd : ∀ i, M.cross i i = 0)
    (p : I → ℝ) (C : Finset I) (b : I → ℝ)
    (hf : Feasible (attachmentData p M) C b p) :
    MetricScaffold M ∧ (∀ i ∈ C, M.pendant i = b i) := by
  sorry

theorem metric_fiber (D : AttachmentData I) (C : Finset I) (b p : I → ℝ)
    (M : AttachmentParameters I) :
    (Law p ∧ MetricScaffold M ∧ (∀ i ∈ C, M.pendant i = b i) ∧ attachmentData p M = D) ↔
      (Feasible D C b p ∧ M = decode p D) := by
  sorry

theorem metric_image (D : AttachmentData I) (C : Finset I) (b : I → ℝ) :
    (∃ p M, Law p ∧ MetricScaffold M ∧ (∀ i ∈ C, M.pendant i = b i) ∧ attachmentData p M = D) ↔
      ∃ p, Feasible D C b p := by
  sorry

omit [DecidableEq I] in
theorem sum_mix (p q : I → ℝ) (t : ℝ) :
    (∑ i, mix p q t i) = (1 - t) * (∑ i, p i) + t * ∑ i, q i := by
  sorry

omit [DecidableEq I] in
theorem mix_dot (p q x : I → ℝ) (t : ℝ) :
    (∑ i, mix p q t i * x i) =
      (1 - t) * (∑ i, p i * x i) + t * ∑ i, q i * x i := by
  sorry

omit [DecidableEq I] in
theorem mix_pendant (D : AttachmentData I) (p q : I → ℝ) (t : ℝ) (i : I) :
    weightedPendant D (mix p q t) i =
      (1 - t) * weightedPendant D p i + t * weightedPendant D q i := by
  sorry

omit [DecidableEq I] in
theorem mix_child (D : AttachmentData I) (p q : I → ℝ) (t : ℝ) :
    affineChild D (mix p q t) = (1 - t) * affineChild D p + t * affineChild D q := by
  sorry

omit [DecidableEq I] in
theorem mix_law (p q : I → ℝ) (hp : Law p) (hq : Law q)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : Law (mix p q t) := by
  sorry

omit [Fintype I] [DecidableEq I] in
theorem mix_bound (s t x y a b c : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : x ≤ a * c) (hy : y ≤ b * c) :
    s * x + t * y ≤ (s * a + t * b) * c := by
  sorry

omit [Fintype I] [DecidableEq I] in
theorem mix_side_bound (s t x y a b c : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : 2 * x ≤ a * c) (hy : 2 * y ≤ b * c) :
    2 * (s * x + t * y) ≤ (s * a + t * b) * c := by
  sorry

omit [DecidableEq I] in
theorem feasible_segment (D : AttachmentData I) (C : Finset I) (b p q : I → ℝ)
    (hp : Feasible D C b p) (hq : Feasible D C b q)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : Feasible D C b (mix p q t) := by
  sorry

omit [Fintype I] [DecidableEq I] in
theorem mix_injective (p q : I → ℝ) (hne : p ≠ q) : Function.Injective (mix p q) := by
  sorry

theorem metric_segment (D : AttachmentData I) (C : Finset I) (b p q : I → ℝ)
    (hp : Feasible D C b p) (hq : Feasible D C b q) (hne : p ≠ q) :
    Function.Injective (mix p q) ∧
      ∀ t, 0 ≤ t → t ≤ 1 →
        Law (mix p q t) ∧ MetricScaffold (decode (mix p q t) D) ∧
        (∀ i ∈ C, (decode (mix p q t) D).pendant i = b i) ∧
        attachmentData (mix p q t) (decode (mix p q t) D) = D := by
  sorry

omit [Fintype I] in
theorem graft_diagonal (K : Core I) (a b : I → ℝ) (c : ℝ) (i : I) :
    (graft K a b c).cross i i = 0 := by
  sorry

omit [Fintype I] in
theorem graft_metric (K : Core I) (hK : MetricScaffold (ground K)) (a b : I → ℝ)
    (c : ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : 0 ≤ c) :
    MetricScaffold (graft K a b c) := by
  sorry

theorem graft_totals (K : Core I) (a b p x z q : I → ℝ) (c e : ℝ)
    (h : attachmentData p (graft K a b c) = attachmentData q (graft K x z e)) :
    ∀ i, a i + b i = x i + z i := by
  sorry

theorem decode_graft (D : AttachmentData I) (K : Core I) (a b p q : I → ℝ) (c : ℝ)
    (h : attachmentData p (graft K a b c) = D) :
    decode q D = graft K (armLength D (fun i => a i + b i) q)
      (recoverPendant q D) (recoverAttachmentChild q D) := by
  sorry

theorem forked_bound (K : Core I) (hk : Forked K) (a b p q : I → ℝ) (c : ℝ)
    (N : AttachmentParameters I) (hn : MetricScaffold N)
    (h : attachmentData p (graft K a b c) = attachmentData q N) (i : I) :
    N.pendant i ≤ a i + b i := by
  sorry

theorem forked_lift (D : AttachmentData I) (K : Core I) (hk : Forked K)
    (a b p q : I → ℝ) (c : ℝ) (C : Finset I) (z : I → ℝ)
    (h : attachmentData p (graft K a b c) = D) (hf : Feasible D C z q) :
    ∃ x y e, (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧ 0 ≤ e ∧
      (∀ i ∈ C, y i = z i) ∧ decode q D = graft K x y e ∧
      attachmentData q (graft K x y e) = D := by
  sorry

theorem forked_unique (K L : Core I) (hk : Forked K) (hl : Forked L)
    (a b p x z q : I → ℝ) (c e : ℝ)
    (hK : MetricScaffold (ground K)) (hL : MetricScaffold (ground L))
    (h : attachmentData p (graft K a b c) = attachmentData q (graft L x z e)) :
    K = L ∧ ∀ i, a i + b i = x i + z i := by
  sorry

theorem graft_interior (K : Core I) (a b p : I → ℝ) (c : ℝ) (C : Finset I)
    (z : I → ℝ) (h : PositiveGraft C z p a b c) :
    Interior (attachmentData p (graft K a b c)) C z (fun i => a i + b i) p := by
  sorry

omit [DecidableEq I] in
theorem interior_graft (D : AttachmentData I) (C : Finset I) (z u q : I → ℝ)
    (h : Interior D C z u q) :
    PositiveGraft C z q (armLength D u q) (recoverPendant q D) (recoverAttachmentChild q D) := by
  sorry

theorem interior_realization (D : AttachmentData I) (K : Core I) (a b p : I → ℝ) (c : ℝ)
    (C : Finset I) (z q : I → ℝ) (h : attachmentData p (graft K a b c) = D)
    (hq : Interior D C z (fun i => a i + b i) q) :
    PositiveGraft C z q (armLength D (fun i => a i + b i) q)
      (recoverPendant q D) (recoverAttachmentChild q D) ∧
    attachmentData q (graft K (armLength D (fun i => a i + b i) q)
      (recoverPendant q D) (recoverAttachmentChild q D)) = D := by
  sorry

theorem positive_graft_fiber (D : AttachmentData I) (K : Core I)
    (a b p x y q : I → ℝ) (c e : ℝ) (C : Finset I) (z : I → ℝ)
    (h : attachmentData p (graft K a b c) = D) :
    (PositiveGraft C z q x y e ∧ attachmentData q (graft K x y e) = D) ↔
      (Interior D C z (fun i => a i + b i) q ∧
       x = armLength D (fun i => a i + b i) q ∧
       y = recoverPendant q D ∧ e = recoverAttachmentChild q D) := by
  sorry

omit [Fintype I] [DecidableEq I] in
theorem positive_step (x y : ℝ) (hx : 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ → 0 < (1 - t) * x + t * y := by
  sorry

omit [Fintype I] in
theorem common_step (S : Finset I) (x y : I → ℝ) (hx : ∀ i, 0 < x i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ → ∀ i ∈ S, 0 < mix x y t i := by
  sorry

omit [DecidableEq I] in
theorem calibration_mix (D : AttachmentData I) (C : Finset I) (b p q : I → ℝ)
    (hp : Calibration D C b p) (hq : Calibration D C b q) (t : ℝ) :
    Calibration D C b (mix p q t) := by
  sorry

theorem interior_step (D : AttachmentData I) (C : Finset I) (b u p q : I → ℝ)
    (hp : Interior D C b u p) (hq : Calibration D C b q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ → Interior D C b u (mix p q t) := by
  sorry

theorem interior_unique (D : AttachmentData I) (C : Finset I) (b u p : I → ℝ)
    (hp : Interior D C b u p) :
    (∀ q, Interior D C b u q → q = p) ↔ (∀ q, Calibration D C b q → q = p) := by
  sorry

theorem graft_identifiable (D : AttachmentData I) (K : Core I) (C : Finset I)
    (z a b p : I → ℝ) (c : ℝ) (h : attachmentData p (graft K a b c) = D)
    (hp : PositiveGraft C z p a b c) :
    (∀ q x y e, PositiveGraft C z q x y e → attachmentData q (graft K x y e) = D →
      q = p ∧ x = a ∧ y = b ∧ e = c) ↔
    (∀ q, Calibration D C z q → q = p) := by
  sorry

theorem design_row (D : AttachmentData I) (b q : I → ℝ)
    (hs : ∑ i, q i = 1) (i : I) :
    (∑ j, design D b i j * q j) = weightedPendant D q i - q i * b i +
      (D.rootAnchor i + D.rootHybrid - D.hybridAnchor i) / 2 := by
  sorry

theorem design_calibration (D : AttachmentData I) (C : Finset I) (b p q : I → ℝ)
    (hp : Calibration D C b p) :
    Calibration D C b q ↔
      (∑ j, q j = 1) ∧ ∀ i ∈ C, (∑ j, design D b i j * (q j - p j)) = 0 := by
  sorry

omit [Fintype I] in
theorem short_system (R S : Finset I) (A : I → I → ℝ) (hs : R.card < S.card) :
    ∃ z : I → ℝ, (∃ j ∈ S, z j ≠ 0) ∧ ∀ i ∈ R, (∑ j ∈ S, A i j * z j) = 0 := by
  sorry

theorem incomplete_calibration (D : AttachmentData I) (C : Finset I) (b p : I → ℝ)
    (hp : Calibration D C b p) (u v : I) (hu : u ∉ C) (hv : v ∉ C) (hne : u ≠ v) :
    ∃ q, Calibration D C b q ∧ q ≠ p := by
  sorry

theorem graft_sampling_required (K : Core I) (C : Finset I) (a b p : I → ℝ) (c : ℝ)
    (hp : PositiveGraft C b p a b c) (hu : UniqueGraft K C a b p c) :
    (Finset.univ \ C).card ≤ 1 := by
  sorry

omit [Fintype I] in
theorem shared_symm (F : Finset (Finset I)) (w : Finset I → ℝ) (i j : I) :
    shared F w i j = shared F w j i := by
  sorry

omit [Fintype I] in
theorem shared_nonneg (F : Finset (Finset I)) (w : Finset I → ℝ)
    (hw : ∀ A ∈ F, 0 ≤ w A) (i j : I) : 0 ≤ shared F w i j := by
  sorry

omit [Fintype I] in
theorem shared_le (F : Finset (Finset I)) (w : Finset I → ℝ)
    (hw : ∀ A ∈ F, 0 ≤ w A) (i j k l : I)
    (h : ∀ A ∈ F, i ∈ A → j ∈ A → k ∈ A ∧ l ∈ A) :
    shared F w i j ≤ shared F w k l := by
  sorry

omit [Fintype I] in
theorem shared_nested (F : Finset (Finset I)) (w : Finset I → ℝ)
    (hf : Laminar F) (hw : ∀ A ∈ F, 0 ≤ w A) (i j k : I) :
    min (shared F w i j) (shared F w j k) ≤ shared F w i k := by
  sorry

omit [Fintype I] in
theorem clade_overlap (F : Finset (Finset I)) (w : Finset I → ℝ) (i j : I) :
    overlap (cladeCore F w) i j = shared F w i j := by
  sorry

omit [Fintype I] in
theorem clade_tree (F : Finset (Finset I)) (w : Finset I → ℝ)
    (hf : Laminar F) (hw : ∀ A ∈ F, 0 ≤ w A) : TreeCore (cladeCore F w) := by
  sorry

omit [Fintype I] [DecidableEq I] in
theorem overlap_symm (K : Core I) (h : TreeCore K) (i j : I) :
    overlap K i j = overlap K j i := by
  sorry

omit [Fintype I] [DecidableEq I] in
theorem overlap_nonneg (K : Core I) (h : TreeCore K) (i j : I) :
    0 ≤ overlap K i j := by
  sorry

omit [Fintype I] [DecidableEq I] in
theorem overlap_le (K : Core I) (h : TreeCore K) (i j : I) :
    overlap K i j ≤ K.height i := by
  sorry

omit [Fintype I] in
theorem cherry_exists (K : Core I) (S : Finset I) (u v : I)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    ∃ i j, Cherry K S i j := by
  sorry

omit [Fintype I] [DecidableEq I] in
theorem cherry_agree (K : Core I) (h : TreeCore K) (S : Finset I)
    (u v : I) (hc : Cherry K S u v) (k : I) (hk : k ∈ S) (hu : k ≠ u) (hv : k ≠ v) :
    overlap K k u = overlap K k v := by
  sorry

omit [Fintype I] in
theorem coalesce_sum (S : Finset I) (u v : I) (hu : u ∈ S) (hv : v ∈ S)
    (hne : u ≠ v) (z f : I → ℝ) :
    (∑ j ∈ S.erase v, f j * coalesce z u v j) =
      (∑ j ∈ S, f j * z j) + (f u - f v) * z v := by
  sorry

omit [Fintype I] in
theorem coalesce_total (S : Finset I) (u v : I) (hu : u ∈ S) (hv : v ∈ S)
    (hne : u ≠ v) (z : I → ℝ) :
    (∑ j ∈ S.erase v, coalesce z u v j) = ∑ j ∈ S, z j := by
  sorry

omit [Fintype I] in
theorem coalesce_outside (K : Core I) (h : TreeCore K) (S : Finset I)
    (u v : I) (hc : Cherry K S u v) (z : I → ℝ) (k : I) (hk : k ∈ S.erase v)
    (hu : k ≠ u) (hs : supporting K (S.erase v) (coalesce z u v) k) :
    0 < coalesce z u v k → 0 < z k ∧ supporting K S z k := by
  sorry

omit [Fintype I] in
theorem cherry_rows (K : Core I) (h : TreeCore K) (S : Finset I)
    (u v : I) (hc : Cherry K S u v) (j : I) (hj : j ∈ S) :
    row K u (overlap K u v) j = row K v (overlap K u v) j := by
  sorry

omit [Fintype I] in
theorem diagonal_shift (K : Core I) (S : Finset I) (i : I) (hi : i ∈ S)
    (z : I → ℝ) (d e : ℝ) :
    (∑ j ∈ S, row K i e j * z j) = (∑ j ∈ S, row K i d j * z j) + (e - d) * z i := by
  sorry

omit [Fintype I] in
theorem coalesce_inside (K : Core I) (h : TreeCore K) (S : Finset I)
    (u v : I) (hc : Cherry K S u v) (z : I → ℝ)
    (hp : 0 < z u ∨ 0 < z v) (hs : supporting K (S.erase v) (coalesce z u v) u) :
    ∃ i ∈ S, 0 < z i ∧ supporting K S z i := by
  sorry

omit [Fintype I] [DecidableEq I] in
theorem no_positive (S : Finset I) (z : I → ℝ)
    (hs : 0 ≤ ∑ j ∈ S, z j) (hp : ¬ ∃ j ∈ S, 0 < z j) :
    ∀ j ∈ S, z j = 0 := by
  sorry

omit [Fintype I] in
theorem supporting_leaf (K : Core I) (h : TreeCore K) (S : Finset I)
    (z : I → ℝ) (hs : 0 ≤ ∑ j ∈ S, z j) (hp : ∃ j ∈ S, 0 < z j) :
    ∃ i ∈ S, 0 < z i ∧ supporting K S z i := by
  sorry

theorem design_graft (K : Core I) (a b p : I → ℝ) (c : ℝ) (i j : I) :
    design (attachmentData p (graft K a b c)) b i j =
      row K i (K.height i + a i) j := by
  sorry

theorem signed_row (K : Core I) (hk : TreeCore K) (a b p : I → ℝ) (c : ℝ)
    (ha : ∀ i, 0 < a i) (z : I → ℝ) (hs : (∑ i, z i) = 0) (hz : ∃ i, 0 < z i) :
    ∃ i, 0 < z i ∧ 0 < ∑ j, design (attachmentData p (graft K a b c)) b i j * z j := by
  sorry

theorem tree_calibration (K : Core I) (hk : TreeCore K)
    (C : Finset I) (a b p : I → ℝ) (c : ℝ)
    (ha : ∀ i, 0 < a i) (hp : Calibration (attachmentData p (graft K a b c)) C b p)
    (hc : (Finset.univ \ C).card ≤ 1) (q : I → ℝ)
    (hq : Calibration (attachmentData p (graft K a b c)) C b q) : q = p := by
  sorry

theorem tree_sampling (K : Core I) (hk : TreeCore K) (C : Finset I) (a b p : I → ℝ)
    (c : ℝ) (hp : PositiveGraft C b p a b c) :
    UniqueGraft K C a b p c ↔ (Finset.univ \ C).card ≤ 1 := by
  sorry

theorem tree_witness_sampling (K : Core I) (hk : TreeCore K) (C : Finset I)
    (a b p : I → ℝ) (c : ℝ) (hp : PositiveGraft C b p a b c)
    (d : {i // i ∈ C} → ℝ) :
    (∀ (q : I → ℝ) (N : AttachmentParameters I) (e : {i // i ∈ C} → ℝ),
      Law q → MetricScaffold N → witnessData p (graft K a b c) d = witnessData q N e →
        q = p ∧ N = graft K a b c ∧ e = d) ↔ (Finset.univ \ C).card ≤ 1 := by
  sorry

theorem weighted_hybrid (p a : I → ℝ) (hp : ∑ i, p i = 1) (b : ℝ) (i : I) :
    (∑ j, p j * (b + if j = i then 0 else a j + a i)) =
      b + (∑ j, p j * a j) + a i - 2 * (p i * a i) := by
  sorry

theorem distance_eq_summary (P : Parameters I C) (hp : ∑ i, P.prob i = 1)
    (x y : Tip I C) : distance P x y = summaryDistance (summary P) x y := by
  sorry

theorem sameDistances_of_summary_eq (P Q : Parameters I C)
    (hp : ∑ i, P.prob i = 1) (hq : ∑ i, Q.prob i = 1)
    (h : summary P = summary Q) : SameDistances P Q := by
  sorry

theorem recover_trunk (P : Parameters I C) (hp : ∑ i, P.prob i = 1)
    (i j : I) (hij : i ≠ j) :
    (distance P .root (.anchor i) + distance P .root (.anchor j) -
      distance P (.anchor i) (.anchor j)) / 2 = P.trunk := by
  sorry

theorem recover_total (P : Parameters I C) (hp : ∑ i, P.prob i = 1) (i : I) :
    distance P .root (.anchor i) - P.trunk = total P i := by
  sorry

theorem recover_mass (P : Parameters I C) (hp : ∑ i, P.prob i = 1) (i : I) :
    (distance P .root .hybrid + distance P .root (.anchor i) -
      distance P .hybrid (.anchor i)) / 2 - P.trunk = mass P i := by
  sorry

theorem recover_child (P : Parameters I C) (hp : ∑ i, P.prob i = 1) :
    distance P .root .hybrid - P.trunk - (∑ i, mass P i) = P.child := by
  sorry

theorem recover_markedArm (P : Parameters I C) (hp : ∑ i, P.prob i = 1)
    (i : {i // i ∈ C}) :
    (distance P .root (.anchor i) + distance P .root (.witness i) -
      distance P (.anchor i) (.witness i)) / 2 - P.trunk = P.arm i := by
  sorry

theorem recover_witness (P : Parameters I C) (hp : ∑ i, P.prob i = 1)
    (i : {i // i ∈ C}) :
    distance P .root (.witness i) - P.trunk - P.arm i = P.witness i := by
  sorry

theorem summary_eq_of_sameDistances [Nontrivial I] (P Q : Parameters I C)
    (hp : ∑ i, P.prob i = 1) (hq : ∑ i, Q.prob i = 1)
    (h : SameDistances P Q) : summary P = summary Q := by
  sorry

theorem sameDistances_iff_summary_eq [Nontrivial I] (P Q : Parameters I C)
    (hp : ∑ i, P.prob i = 1) (hq : ∑ i, Q.prob i = 1) :
    SameDistances P Q ↔ summary P = summary Q := by
  sorry

omit [DecidableEq I] in
theorem mass_pos (P : Parameters I C) (hP : Valid P) (i : I) : 0 < mass P i := by
  sorry

omit [DecidableEq I] in
theorem total_pos (P : Parameters I C) (hP : Valid P) (i : I) : 0 < total P i := by
  sorry

omit [DecidableEq I] in
theorem self_in_fiber (P : Parameters I C) (hP : Valid P) :
    ProbabilityFiber P P.prob := by
  sorry

omit [DecidableEq I] in
theorem probabilityFiber_iff (P : Parameters I C) (hP : Valid P) (q : I → ℝ) :
    ProbabilityFiber P q ↔
      (∑ i, q i = 1) ∧ (∀ i ∈ C, q i = P.prob i) ∧
        (∀ i, mass P i / total P i < q i) := by
  sorry

omit [DecidableEq I] in
theorem reparameterize_valid (P : Parameters I C) (hP : Valid P)
    (q : I → ℝ) (hq : ProbabilityFiber P q) : Valid (reparameterize P q) := by
  sorry

omit [Fintype I] [DecidableEq I] in
theorem summary_reassemble (P : Parameters I C)
    (q : I → ℝ) (hq : ∀ i, 0 < q i)
    (hm : ∀ i ∈ C, P.arm i * q i = mass P i) :
    summary (reparameterize P q) = summary P := by
  sorry

omit [DecidableEq I] in
theorem reparameterize_summary (P : Parameters I C) (hP : Valid P)
    (q : I → ℝ) (hq : ProbabilityFiber P q) :
    summary (reparameterize P q) = summary P := by
  sorry

omit [DecidableEq I] in
theorem reparameterize_self (P : Parameters I C) (hP : Valid P) :
    reparameterize P P.prob = P := by
  sorry

omit [DecidableEq I] in
theorem fiber_of_summary_eq (P Q : Parameters I C) (hP : Valid P) (hQ : Valid Q)
    (h : summary P = summary Q) : ProbabilityFiber P Q.prob := by
  sorry

omit [Fintype I] [DecidableEq I] in
theorem quotient_of_summary_eq (P Q : Parameters I C)
    (hQ : ∀ i, 0 < Q.prob i) (h : summary P = summary Q) : Q = reparameterize P Q.prob := by
  sorry

omit [DecidableEq I] in
theorem eq_reparameterize_of_summary_eq (P Q : Parameters I C)
    (hQ : Valid Q) (h : summary P = summary Q) : Q = reparameterize P Q.prob := by
  sorry

theorem fiber_realization (P : Parameters I C) (hP : Valid P)
    (q : I → ℝ) (hq : ProbabilityFiber P q) :
    Valid (reparameterize P q) ∧ SameDistances P (reparameterize P q) := by
  sorry

theorem complete_fiber [Nontrivial I] (P : Parameters I C) (hP : Valid P)
    (Q : Parameters I C) :
    (Valid Q ∧ SameDistances P Q) ↔
      (ProbabilityFiber P Q.prob ∧ Q = reparameterize P Q.prob) := by
  sorry

theorem known_probabilities_identify [Nontrivial I] (P Q : Parameters I C)
    (hP : Valid P) (hQ : Valid Q) (hD : SameDistances P Q) (hp : P.prob = Q.prob) :
    P = Q := by
  sorry

theorem probabilities_unique_of_sampling (P : Parameters I C) (hP : Valid P)
    (hC : (Finset.univ \ C).card ≤ 1) (q : I → ℝ) (hq : ProbabilityFiber P q) :
    q = P.prob := by
  sorry

theorem identifiable_of_sampling [Nontrivial I] (P : Parameters I C) (hP : Valid P)
    (hC : (Finset.univ \ C).card ≤ 1) : Identifiable P := by
  sorry

omit [DecidableEq I] in
theorem lower_lt_probability (P : Parameters I C) (hP : Valid P) (i : I) :
    mass P i / total P i < P.prob i := by
  sorry

theorem sum_shift (p : I → ℝ) (i j : I) (δ : ℝ) :
    (∑ k, shift p i j δ k) = ∑ k, p k := by
  sorry

theorem transfer_in_fiber (P : Parameters I C) (hP : Valid P)
    (i j : I) (hij : i ≠ j) (hi : i ∉ C) (hj : j ∉ C)
    (δ : ℝ) (hδ : 0 < δ)
    (hδj : δ < P.prob j - mass P j / total P j) :
    ProbabilityFiber P (shift P.prob i j δ) := by
  sorry

omit [Fintype I] in
theorem transfer_distinct (p : I → ℝ) (i j : I) (hij : i ≠ j)
    (δ ε : ℝ) (hδε : δ ≠ ε) : shift p i j δ ≠ shift p i j ε := by
  sorry

omit [Fintype I] in
theorem transfer_parameters_distinct (P : Parameters I C) (i j : I) (hij : i ≠ j)
    (δ ε : ℝ) (hδε : δ ≠ ε) :
    reparameterize P (shift P.prob i j δ) ≠
      reparameterize P (shift P.prob i j ε) := by
  sorry

theorem two_uncalibrated_ambiguity (P : Parameters I C) (hP : Valid P)
    (i j : I) (hij : i ≠ j) (hi : i ∉ C) (hj : j ∉ C) :
    ∃ Q, Valid Q ∧ SameDistances P Q ∧ P ≠ Q := by
  sorry

theorem identifiable_iff_sampling [Nontrivial I] (P : Parameters I C) (hP : Valid P) :
    Identifiable P ↔ (Finset.univ \ C).card ≤ 1 := by
  sorry

omit [DecidableEq I] in
theorem boundary_mass_bound (P : Parameters I C) (hP : NonnegativeStar P) (i : I) :
    mass P i ≤ P.prob i * total P i := by
  sorry

omit [DecidableEq I] in
theorem boundary_of_summary (P Q : Parameters I C) (hQ : NonnegativeStar Q)
    (h : summary P = summary Q) : BoundaryFiber P Q.prob := by
  sorry

theorem boundary_realization (P : Parameters I C) (hP : NonnegativeStar P)
    (q : I → ℝ) (hq : BoundaryFiber P q) :
    NonnegativeStar (reparameterize P q) ∧ SameDistances P (reparameterize P q) := by
  sorry

theorem boundary_fiber [Nontrivial I] (P : Parameters I C) (hP : NonnegativeStar P)
    (Q : Parameters I C) :
    (NonnegativeStar Q ∧ SameDistances P Q) ↔
      (BoundaryFiber P Q.prob ∧ Q = reparameterize P Q.prob) := by
  sorry

omit [DecidableEq I] in
theorem slack_gap (P : Parameters I C) (hP : NonnegativeStar P) (j : I) :
    Slack P j ↔ mass P j / total P j < P.prob j := by
  sorry

omit [DecidableEq I] in
theorem weak_lower_bound (P : Parameters I C) (hP : NonnegativeStar P)
    (q : I → ℝ) (hq : BoundaryFiber P q) (i : I) :
    mass P i / total P i ≤ q i := by
  sorry

omit [DecidableEq I] in
theorem rigid_probabilities (P : Parameters I C) (hP : NonnegativeStar P)
    (hr : Rigid P) (q : I → ℝ) (hq : BoundaryFiber P q) : q = P.prob := by
  sorry

theorem boundary_transfer (P : Parameters I C) (hP : NonnegativeStar P)
    (i j : I) (hij : i ≠ j) (hi : Free P i) (hj : Free P j)
    (δ : ℝ) (hδ : 0 < δ) (hd : δ < P.prob j - mass P j / total P j) :
    BoundaryFiber P (shift P.prob i j δ) := by
  sorry

theorem boundary_sampling [Nontrivial I] (P : Parameters I C) (hP : NonnegativeStar P) :
    BoundaryIdentifiable P ↔ Rigid P := by
  sorry

end MultiParentChallenge
