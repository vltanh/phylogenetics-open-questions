module

public import FastFlank.ZoneMachine

/-! Word-law and boundary calculations for the finite-time three-zone model. -/

@[expose] public section

namespace FastFlank

open FastFlank
open scoped BigOperators

private def slicedZones {A : Type} {k : ℕ} {w : LeafWords A k}
    (a b : Prefix w) : SegmentedWords A k :=
  ![fun i => (w i).take (a i).val,
    fun i => ((w i).drop (a i).val).take ((b i).val - (a i).val),
    fun i => (w i).drop (b i).val]

private theorem sliced_concat {A : Type} {k : ℕ} {w : LeafWords A k}
    (a b : Prefix w) (ordered : ∀ i, a i ≤ b i) :
    concatZones (slicedZones a b) = w := by
  funext i
  have ab : (a i).val ≤ (b i).val := ordered i
  have drops : ((w i).drop (a i).val).drop ((b i).val - (a i).val) = (w i).drop (b i).val := by
    simp [List.drop_drop, Nat.add_sub_of_le ab]
  change (w i).take (a i).val ++
    ((w i).drop (a i).val).take ((b i).val - (a i).val) ++ (w i).drop (b i).val = w i
  rw [List.append_assoc, ← drops, List.take_append_drop, List.take_append_drop]

private theorem sliced_lengths {A : Type} {k : ℕ} {w : LeafWords A k}
    (a b : Prefix w) (ordered : ∀ i, a i ≤ b i) (i : Fin k) :
    (slicedZones a b 0 i).length = (a i).val ∧
    (slicedZones a b 0 i).length + (slicedZones a b 1 i).length = (b i).val := by
  have aLen : (a i).val ≤ (w i).length := by have := (a i).isLt; omega
  have bLen : (b i).val ≤ (w i).length := by have := (b i).isLt; omega
  have ab : (a i).val ≤ (b i).val := ordered i
  have abLen : (b i).val - (a i).val ≤ (w i).length - (a i).val :=
    Nat.sub_le_sub_right bLen _
  change ((w i).take (a i).val).length = (a i).val ∧
    ((w i).take (a i).val).length + (((w i).drop (a i).val).take ((b i).val - (a i).val)).length =
      (b i).val
  simp [List.length_take, List.length_drop, min_eq_left aLen, min_eq_left abLen,
    Nat.add_sub_of_le ab]

private theorem concat_sliced {A : Type} {k : ℕ} {w : LeafWords A k}
    (x : SegmentedWords A k) (words : concatZones x = w) :
    ∃ a b : Prefix w, (∀ i, a i ≤ b i) ∧ slicedZones a b = x := by
  have join (i : Fin k) : w i = x 0 i ++ x 1 i ++ x 2 i := by
    exact (congrFun words i).symm
  have length (i : Fin k) : (w i).length = (x 0 i).length + (x 1 i).length + (x 2 i).length := by
    rw [join i, List.length_append, List.length_append]
  let a : Prefix w := fun i => ⟨(x 0 i).length, by have := length i; omega⟩
  let b : Prefix w := fun i => ⟨(x 0 i).length + (x 1 i).length, by have := length i; omega⟩
  refine ⟨a, b, fun i => Nat.le_add_right _ _, ?_⟩
  funext phase i
  fin_cases phase
  · change (w i).take (x 0 i).length = x 0 i
    rw [join i, List.append_assoc]
    simp
  · change ((w i).drop (x 0 i).length).take ((x 0 i).length + (x 1 i).length - (x 0 i).length) =
        x 1 i
    rw [join i, List.append_assoc]
    simp
  · change (w i).drop ((x 0 i).length + (x 1 i).length) = x 2 i
    have appendLength : (x 0 i ++ x 1 i).length = (x 0 i).length + (x 1 i).length :=
      List.length_append
    rw [join i, ← appendLength]
    simp

private theorem splitWeight_sliced {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (w : LeafWords A k) (a b : Prefix w) :
    splitWeight t m w a b =
      if ∀ i, a i ≤ b i then segmentedMass t m (slicedZones a b) else 0 := by
  by_cases h : ∀ i, a i ≤ b i
  · simp [splitWeight, segmentedMass, slicedZones, h, Fin.prod_univ_succ, mul_assoc]
  · simp [splitWeight, h]

/-- Theorem 1, equation (1) and joint boundary weights. -/
theorem splitLikelihood
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid)
    (w : LeafWords A k) :
    rawMass t m w = ∑ a : Prefix w, ∑ b : Prefix w, splitWeight t m w a b := by
  classical
  let single : Prefix w × Prefix w → SegmentedWords A k := fun d => slicedZones d.1 d.2
  let ordered (d : Prefix w × Prefix w) : Prop := ∀ i, d.1 i ≤ d.2 i
  let good := Finset.univ.filter ordered
  have good_iff (d : Prefix w × Prefix w) : d ∈ good ↔ ordered d := by simp [good]
  have supported (x : SegmentedWords A k) : x ∈ good.image single ↔ concatZones x = w := by
    constructor
    · intro belongs
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp belongs
      exact sliced_concat d.1 d.2 ((good_iff d).mp hd)
    · intro sameWords
      obtain ⟨a, b, h, equal⟩ := concat_sliced x sameWords
      exact Finset.mem_image.mpr ⟨(a, b), (good_iff (a, b)).mpr h, equal⟩
  have inject (u v : Prefix w × Prefix w) (hu : u ∈ good) (hv : v ∈ good)
      (same : single u = single v) : u = v := by
    have bounds (i : Fin k) := sliced_lengths u.1 u.2 ((good_iff u).mp hu) i
    have bounds' (i : Fin k) := sliced_lengths v.1 v.2 ((good_iff v).mp hv) i
    apply Prod.ext
    · funext i
      apply Fin.ext
      exact (bounds i).1.symm.trans (((congrArg (fun f : SegmentedWords A k => (f 0 i).length) same)).trans
        (bounds' i).1)
    · funext i
      apply Fin.ext
      exact (bounds i).2.symm.trans (((congrArg (fun f : SegmentedWords A k =>
        (f 0 i).length + (f 1 i).length) same)).trans (bounds' i).2)
  unfold rawMass pushforward
  rw [tsum_eq_sum (s := good.image single)]
  · calc
      _ = ∑ x ∈ good.image single, segmentedMass t m x := by
        apply Finset.sum_congr rfl
        intro x present
        simp [(supported x).mp present]
      _ = ∑ d ∈ good, segmentedMass t m (single d) := by
        have injOn : Set.InjOn single (good : Set (Prefix w × Prefix w)) := by
          intro u hu v hv same
          exact inject u v hu hv same
        rw [Finset.sum_image injOn]
      _ = _ := by
        rw [← Fintype.sum_prod_type' (splitWeight t m w), Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d _
        exact (splitWeight_sliced t m w d.1 d.2).symm
  · intro x outside
    exact ite_eq_right (fun same => outside ((supported x).mpr same))


/-- The ordered three-phase machine realizes the cut and raw masses if the single-zone machines
realize their normalized TKF91 laws. -/
private theorem connectorMarginals_of_single_zones {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (H : Fin 3 → SingleZoneHMM A k)
    (realized : ∀ j, (H j).Realizes (zoneMass t (m.params j) (m.clock j))) :
    ∃ h : ZonedHMM A k, h.Ordered ∧
      ∀ w : LeafWords A k, h.rawPathMass w = rawMass t m w ∧
        (∀ a b : Prefix w, h.splitPathMass w a b = splitWeight t m w a b) ∧
        (0 < rawMass t m w →
          (∀ a : Prefix w,
            (∑ b : Prefix w, h.splitPathMass w a b) / h.rawPathMass w =
              (∑ b : Prefix w, splitWeight t m w a b) / rawMass t m w) ∧
          (∀ b : Prefix w,
            (∑ a : Prefix w, h.splitPathMass w a b) / h.rawPathMass w =
              (∑ a : Prefix w, splitWeight t m w a b) / rawMass t m w)) := by
  refine ⟨stitchZones H,stitchZones_ordered H,?_⟩
  intro w
  have raw : (stitchZones H).rawPathMass w = rawMass t m w := by
    have reduction := stitch_matches_segmented t m H realized (fun z => concatZones z = w)
    unfold ZonedHMM.rawPathMass rawMass pushforward
    refine (tsum_congr fun x => ?_).trans (reduction.trans (tsum_congr fun z => ?_))
    · by_cases eq : concatZones ((stitchZones H).pathWords x) = w <;> simp [eq]
    · by_cases eq : concatZones z = w <;> simp [eq]
  have split (a b : Prefix w) : (stitchZones H).splitPathMass w a b = splitWeight t m w a b := by
    let event (z : SegmentedWords A k) := concatZones z = w ∧
      (∀ i, (z 0 i).length = (a i).val) ∧ (∀ i, (z 0 i).length+(z 1 i).length = (b i).val)
    have reduction := stitch_matches_segmented t m H realized event
    have splitRaw : (stitchZones H).splitPathMass w a b =
        ∑' z, @ite ℝ (event z) (Classical.propDecidable _) (segmentedMass t m z) 0 := by
      refine (tsum_congr fun x => ?_).trans reduction
      by_cases e : event ((stitchZones H).pathWords x)
      · have unfolded := e
        simp only [event] at unfolded
        simp only [ite_eq_left e,ite_eq_left unfolded]
      · have unfolded := e
        simp only [event] at unfolded
        simp only [ite_eq_right e,ite_eq_right unfolded]
    rw [splitRaw,splitWeight_sliced]
    have sufficient (z : SegmentedWords A k) (yes : event z) :
        (∀ i, a i ≤ b i) ∧ z = slicedZones a b := by
      obtain ⟨a',b',ordered,triple⟩ := concat_sliced z yes.1
      have sameA : a' = a := by
        funext i
        apply Fin.ext
        exact (sliced_lengths a' b' ordered i).1.symm.trans (by rw [triple]; exact yes.2.1 i)
      have sameB : b' = b := by
        funext i
        apply Fin.ext
        exact (sliced_lengths a' b' ordered i).2.symm.trans (by rw [triple]; exact yes.2.2 i)
      subst a'
      subst b'
      exact ⟨ordered,triple.symm⟩
    by_cases ordered : ∀ i, a i ≤ b i
    · rw [ite_eq_left ordered,tsum_eq_single (slicedZones a b)]
      · have native : event (slicedZones a b) := ⟨sliced_concat a b ordered,
          fun i => (sliced_lengths a b ordered i).1,fun i => (sliced_lengths a b ordered i).2⟩
        exact ite_eq_left native
      · intro z ne
        exact ite_eq_right (fun yes => ne (sufficient z yes).2)
    · have none (z : SegmentedWords A k) : ¬ event z := fun yes => ordered (sufficient z yes).1
      simp [ordered,none]
  refine ⟨raw,split,fun _ => ⟨?_,?_⟩⟩
  · intro a
    simp_rw [split,raw]
  · intro b
    simp_rw [split,raw]

/-- Theorem 1, finite three-copy machine and core boundary posteriors. -/
theorem connectorMarginals
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid) :
    ∃ h : ZonedHMM A k, h.Ordered ∧
      ∀ w : LeafWords A k, h.rawPathMass w = rawMass t m w ∧
        (∀ a b : Prefix w, h.splitPathMass w a b = splitWeight t m w a b) ∧
        (0 < rawMass t m w →
          (∀ a : Prefix w,
            (∑ b : Prefix w, h.splitPathMass w a b) / h.rawPathMass w =
              (∑ b : Prefix w, splitWeight t m w a b) / rawMass t m w) ∧
          (∀ b : Prefix w,
            (∑ a : Prefix w, h.splitPathMass w a b) / h.rawPathMass w =
              (∑ a : Prefix w, splitWeight t m w a b) / rawMass t m w)) := by
  have single (j : Fin 3) := existsSingleZoneHMM t (m.params j) (m.clock j) ht (hm.1 j) (hm.2 j).le
  choose H law using single
  exact connectorMarginals_of_single_zones t m H law

/-- Theorem 2, segmented, unsegmented and boundary-marked total variation. -/
theorem independenceBound
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid) :
    let bound := flankBound t (m.params 0) (m.clock 0) +
      flankBound t (m.params 2) (m.clock 2)
    tv (segmentedMass t m) (localSegmentedMass t m) ≤ bound ∧
      tv (rawMass t m) (rawLocalMass t m) ≤ bound ∧
      tv (pushforward withBoundary (segmentedMass t m))
        (pushforward withBoundary (localSegmentedMass t m)) ≤ bound ∧
      bound ≤ 2 * (flankFirstMomentBound t (m.params 0) (m.clock 0) +
        flankFirstMomentBound t (m.params 2) (m.clock 2)) := by
  exact independenceBound_fromNormalizedLaws t m ht hm

/-- Theorem 2, probability of a pendant edge retaining a mortal family. -/
theorem inheritedFlankProbability
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid) :
    1 - cleanZoneProbability t (m.params 0) (m.clock 0) *
        cleanZoneProbability t (m.params 2) (m.clock 2) ≤
      flankFirstMomentBound t (m.params 0) (m.clock 0) +
        flankFirstMomentBound t (m.params 2) (m.clock 2) := by
  exact inheritedFlankProbability_unionBound t m ht hm

/-- Lemma 1, stationary pair length generating function. -/
theorem pairLengthPGF
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (c u v : ℝ) (i j : Fin k)
    (ht : t.Valid) (hp : p.Valid) (hc : 0 < c) (hij : i ≠ j)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    lengthPGF (pairMass i j (zoneMass t p c)) u v =
      (1-rho p)^2 / ((1-rho p*u)*(1-rho p*v) -
        rho p * decay p (c*t.distance i j)*(1-u)*(1-v)) := by
  exact pairLengthPGF_fromWords t p c u v i j ht hp hc hij hu hv

/-- Theorem 3, explicit lower bound on the distance to independence. -/
theorem pairDependenceBound
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (c : ℝ) (i j : Fin k)
    (ht : t.Valid) (hp : p.Valid) (hc : 0 < c) (hij : i ≠ j) :
    dependenceBound (rho p) (decay p (c*t.distance i j)) ≤
      tv (pairMass i j (zoneMass t p c)) (productWords (stationary p) (stationary p)) := by
  exact pairDependenceBound_fromPGF t p c i j ht hp hc hij

/-- Theorem 3, exact asymptotic growth scale of the fast clock. -/
theorem longFlankCriterion
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (c : ℕ → ℝ)
    (ht : t.Valid) (hp : p.Valid) (hc : ∀ n, 0 < c n) :
    Filter.Tendsto (fun n : ℕ =>
      let pₙ := setMean p (n : ℝ)
      tv (zoneMass t pₙ (c n)) (independentZone pₙ)) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun n : ℕ => c n / ((n : ℝ) + 1)) Filter.atTop Filter.atTop := by
  exact longFlankCriterion_fromWordBounds t p c ht hp hc

/-- Theorem 3, sufficient finite fast clock for a fixed tolerance. -/
theorem fastClockTolerance
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (n d c e : ℝ)
    (ht : t.Valid) (hp : p.Valid) (hn : 0 < n)
    (hd : 0 < d) (hpendant : ∀ i, d ≤ t.pendant i)
    (he₀ : 0 < e) (he₁ : e < 1)
    (hc : (n+1) * Real.log (2 * (k : ℝ) / e) / d ≤ c) :
    tv (zoneMass t (setMean p n) c) (independentZone (setMean p n)) ≤ e := by
  exact fastClockTolerance_fromFlankBound t p n d c e ht hp hn hd hpendant he₀ he₁ hc

/-- Theorem 4, substring discrimination and asymptotic flank independence. -/
theorem observableSeparation
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (i j : Fin k)
    (ht : t.Valid) (hp : p.Valid) (hij : i ≠ j)
    (hletters : ∃ a b : A, a ≠ b ∧ 0 < p.pi a ∧ 0 < p.pi b) :
    Filter.Tendsto (fun n : ℕ =>
      substringMass (threshold p n) (pairMass i j (rawMass t (growingZones p n))))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n : ℕ =>
      let pm := rawMass t (growingZones p n)
      substringMass (threshold p n) (productWords (wordMarginal i pm) (wordMarginal j pm)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ =>
      let q := setMean p (growingN n)
      let f := zoneMass t q (growingFastClock n)
      let g := independentZone q
      tv (fun x : LeafWords A k × LeafWords A k => f x.1 * f x.2)
        (fun x : LeafWords A k × LeafWords A k => g x.1 * g x.2))
      Filter.atTop (nhds 0) := by
  exact ⟨growing_true_substring_limit t p i j ht hp hletters,
    growing_null_substring_limit t p i j ht hp hletters,
    growing_flanks_joint_limit t p ht hp⟩

end FastFlank
