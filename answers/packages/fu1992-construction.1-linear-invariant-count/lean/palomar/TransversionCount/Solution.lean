import TransversionCount.Main

/-! Solutions for the finite transition and invariant-count results. -/

noncomputable section
open scoped BigOperators

namespace TransversionCountChallenge

open TransversionCount TransversionCount.Tree TransversionCount.Packet

theorem source_parameterization (M : Matrix4) :
    Balanced M ↔ ∃ p : Params, sourceMatrix p = M := by
  exact TransversionCount.source_parameterization (M := M)

theorem positive_interpolation (j : Fin 7) (a b : Letter) :
    (1/8 : ℝ) ≤ sourceMatrix (frameParams j) a b ∧
      sourceMatrix (frameParams j) a b ≤ (3/8 : ℝ) := by
  exact TransversionCount.positive_interpolation (j := j) (a := a) (b := b)

theorem elementary_from_positive (i : Fin 7) (x : Vec) :
    elementary i x = ∑ j : Fin 7, frameWeights i j • positiveFrame j x := by
  exact TransversionCount.elementary_from_positive (i := i) (x := x)

theorem fu_li_constraints (M : Matrix4) : FuLiBalanced M ↔ Balanced M := by
  exact TransversionCount.fu_li_constraints (M := M)

theorem source_model_exact (t : Tree) (v : t.Word → ℝ) :
    v ∈ t.InvariantSpace ↔ t.OrdinaryInvariant v := by
  exact TransversionCount.Tree.source_model_exact (t := t) (v := v)

theorem complete_observable_basis (t : Tree) (v : t.Word → ℝ) :
    t.OrdinaryInvariant v ↔ ∀ w, t.state w ≠ .zero → v w = 0 := by
  exact TransversionCount.Tree.complete_observable_basis (t := t) (v := v)

theorem complete_pattern_basis (t : Tree) (f : t.Word → ℝ) :
    f ∈ t.PatternInvariantSpace ↔
      ∀ w, t.state w ≠ .zero → t.inverseObservableMap f w = 0 := by
  exact TransversionCount.Tree.complete_pattern_basis (t := t) (f := f)

theorem tensor_basis_inverse (t : Tree) (f : t.Word → ℝ) :
    t.observableMap (t.inverseObservableMap f) = f := by
  exact TransversionCount.Tree.tensor_basis_inverse (t := t) (f := f)

theorem count_formula (t : Tree) :
    Module.finrank ℝ t.PatternInvariantSpace = 4^t.leaves - t.recursiveSurvivors := by
  exact TransversionCount.Tree.count_formula (t := t)

theorem count_recurrence (l r : Tree) :
    (Tree.fork l r).survivors + 2*l.leaves*r.leaves = l.survivors*r.survivors := by
  exact TransversionCount.Tree.count_recurrence (l := l) (r := r)

theorem exact_merge_count (t : Tree) : t.merges+1 = t.leaves := by
  exact TransversionCount.Tree.exact_merge_count (t := t)

theorem sharp_minimum (t : Tree) :
    (2*(4:ℚ)^t.leaves - 6*t.leaves - 2)/9 ≤
      (Module.finrank ℝ t.PatternInvariantSpace:ℚ) := by
  exact TransversionCount.Tree.sharp_minimum (t := t)

theorem sharp_equality (t : Tree) :
    (Module.finrank ℝ t.PatternInvariantSpace:ℚ) =
      (2*(4:ℚ)^t.leaves - 6*t.leaves - 2)/9 ↔ t.Caterpillar := by
  exact TransversionCount.Tree.sharp_equality (t := t)

theorem caterpillar_attainment (n : ℕ) :
    (Module.finrank ℝ (comb n).PatternInvariantSpace:ℚ) =
      (2*(4:ℚ)^(n+1)-6*(n+1)-2)/9 := by
  exact TransversionCount.Tree.caterpillar_attainment (n := n)

theorem sequential_recurrence (n : ℕ) :
    (Module.finrank ℝ (comb (n+1)).PatternInvariantSpace : ℚ) =
      4 * (Module.finrank ℝ (comb n).PatternInvariantSpace : ℚ) + 2*(n+1) := by
  exact TransversionCount.Tree.sequential_recurrence (n := n)

theorem sequential_five_and_six :
    Module.finrank ℝ (comb 4).PatternInvariantSpace = 224 ∧
      Module.finrank ℝ (comb 5).PatternInvariantSpace = 906 := by
  exact TransversionCount.Tree.sequential_five_and_six

theorem five_leaf_split_two_three :
    Module.finrank ℝ (Tree.fork (comb 1) (comb 2)).PatternInvariantSpace = 308 := by
  exact TransversionCount.Tree.five_leaf_split_two_three

theorem source_iff_ordinary (t : Tree) (v : t.Word → ℝ) :
    t.SourceInvariant v ↔ t.OrdinaryInvariant v := by
  exact TransversionCount.Tree.source_iff_ordinary (t := t) (v := v)

theorem conditional_iff_root_distributions (q : Vec) :
    (∀ i, q i = 0) ↔ ∀ p : Vec, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∑ i, p i * q i) = 0 := by
  exact TransversionCount.Tree.conditional_iff_root_distributions (q := q)

theorem inverseObservableMap_observableMap (t : Tree) (v : t.Word → ℝ) :
    t.inverseObservableMap (t.observableMap v) = v := by
  exact TransversionCount.Tree.inverseObservableMap_observableMap (t := t) (v := v)

theorem pattern_relation (t : Tree) (v : t.Word → ℝ)
    (d : t.Decor Params) (i : Letter) :
    (∑ x, t.observableMap v x * t.patternUnstem d x i) =
      ∑ w, v w * toStates (t.runUnstem operator d w) i := by
  exact TransversionCount.Tree.pattern_relation (t := t) (v := v) (d := d) (i := i)

theorem pattern_dimension (t : Tree) :
    Module.finrank ℝ t.PatternInvariantSpace = Module.finrank ℝ t.InvariantSpace := by
  exact TransversionCount.Tree.pattern_dimension (t := t)

theorem singleton_counts (t : Tree) :
    t.stateCount .e = 1 ∧ t.stateCount .r = t.leaves ∧ t.stateCount .y = t.leaves := by
  exact TransversionCount.Tree.singleton_counts (t := t)

theorem extremal_factorization (a b : ℕ) :
    caterpillarSurvivors (a+b) =
      caterpillarSurvivors a*caterpillarSurvivors b - 2*(a:ℚ)*b +
        (14/81:ℚ)*growthGap a*growthGap b := by
  exact TransversionCount.extremal_factorization (a := a) (b := b)

theorem growthGap_nonnegative (n : ℕ) : 0 ≤ growthGap n := by
  exact TransversionCount.growthGap_nonnegative (n := n)

theorem growthGap_positive (n : ℕ) (hn : 1 < n) : 0 < growthGap n := by
  exact TransversionCount.growthGap_positive (n := n) (hn := hn)

theorem eleven_states : Fintype.card Packet = 11 := by
  exact TransversionCount.Packet.eleven_states

theorem kind_merge (a b : Packet) : (merge a b).kind = Kind.merge a.kind b.kind := by
  exact TransversionCount.Packet.kind_merge (a := a) (b := b)

theorem allows_merge (a b : Packet) (s : Kind) :
    (merge a b).allows s =
      (decide (Kind.merge s (Kind.merge a.kind b.kind) = .zero) &&
        a.allows (Kind.merge s b.kind) && b.allows (Kind.merge s a.kind)) := by
  exact TransversionCount.Packet.allows_merge (a := a) (b := b) (s := s)

theorem allows_initial (a b : Packet) :
    (merge a b).allows .e = true ↔ a.allows b.kind = true ∧ b.allows a.kind = true := by
  exact TransversionCount.Packet.allows_initial (a := a) (b := b)

theorem accepts_swap (a b : Packet) :
    (merge a b).allows .e = (merge b a).allows .e := by
  exact TransversionCount.Packet.accepts_swap (a := a) (b := b)

theorem accepts_rotation (a b c : Packet) :
    (merge (merge a b) c).allows .e = (merge a (merge b c)).allows .e := by
  exact TransversionCount.Packet.accepts_rotation (a := a) (b := b) (c := c)

theorem edgeViews_zero_iff (t c : Tree) (w : t.Word) (x : c.Word) :
    (∀ v ∈ t.edgeViews c, v.shape.state (v.relabel (w,x)) = .zero) ↔
      (t.packet w).allows (c.state x) = true := by
  exact TransversionCount.Tree.edgeViews_zero_iff (t := t) (c := c) (w := w) (x := x)

theorem rootViews_zero_iff (t : Tree) (w : t.Word) :
    (∀ v ∈ t.rootViews, v.shape.state (v.relabel w) = .zero) ↔
      (t.packet w).allows .e = true := by
  exact TransversionCount.Tree.rootViews_zero_iff (t := t) (w := w)

theorem view_relation (t : Tree) (v : t.RootView) (a : t.Word → ℝ)
    (d : v.shape.Decor Params) (i : Letter) :
    (∑ x, t.observableMap a x * v.shape.patternUnstem d (v.relabel x) i) =
      ∑ z, a (v.relabel.symm z) * toStates (v.shape.runUnstem operator d z) i := by
  exact TransversionCount.Tree.view_relation (t := t) (v := v) (a := a) (d := d) (i := i)

theorem weak_pattern_basis (t : Tree) (f : t.Word → ℝ) :
    f ∈ t.WeakInvariantSpace ↔
      ∀ w, (t.packet w).allows .e ≠ true → t.inverseObservableMap f w = 0 := by
  exact TransversionCount.Tree.weak_pattern_basis (t := t) (f := f)

theorem packetCount_eq_recursive (t : Tree) (q : Packet) :
    t.packetCount q = t.recursivePackets q := by
  exact TransversionCount.Tree.packetCount_eq_recursive (t := t) (q := q)

theorem weak_dimension_count (t : Tree) :
    Module.finrank ℝ t.WeakInvariantSpace = t.weakCount := by
  exact TransversionCount.Tree.weak_dimension_count (t := t)

theorem caterpillar_step (n : ℕ) :
    leafStep (caterpillarCounts n) = caterpillarCounts (n+1) := by
  exact TransversionCount.Packet.caterpillar_step (n := n)

theorem comb_packet_counts (n : ℕ) (q : Packet) :
    ((comb n).recursivePackets q : ℚ) = Packet.caterpillarCounts (n+1) q := by
  exact TransversionCount.Tree.comb_packet_counts (n := n) (q := q)

theorem weak_caterpillar_closed (n : ℕ) :
    (Module.finrank ℝ (comb n).WeakInvariantSpace:ℚ) = weakCaterpillarClosed (n+1) := by
  exact TransversionCount.Tree.weak_caterpillar_closed (n := n)

end TransversionCountChallenge
