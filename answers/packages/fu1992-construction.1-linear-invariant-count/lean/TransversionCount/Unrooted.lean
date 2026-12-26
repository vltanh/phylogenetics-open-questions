import TransversionCount.Defs
import TransversionCount.Coordinates
import TransversionCount.Counting

/-! Exact invariant count for the weak intersection over the physical root edges. -/

noncomputable section
open scoped BigOperators

namespace TransversionCount

namespace Kind

theorem merge_comm (a b : Kind) : merge a b = merge b a := by
  cases a <;> cases b <;> rfl

end Kind

namespace Packet

theorem kind_ofLetter (w : Letter) : (ofLetter w).kind = Tree.leaf.state w := by
  fin_cases w <;> rfl

theorem kind_merge (a b : Packet) : (merge a b).kind = Kind.merge a.kind b.kind := by
  cases a <;> cases b <;> rfl

/-- Every table entry agrees with the literal outside-boundary root test. -/
theorem allows_merge (a b : Packet) (s : Kind) :
    (merge a b).allows s =
      (decide (Kind.merge s (Kind.merge a.kind b.kind) = .zero) &&
        a.allows (Kind.merge s b.kind) && b.allows (Kind.merge s a.kind)) := by
  cases a <;> cases b <;> cases s <;> rfl

theorem allows_ofLetter (w : Letter) (s : Kind) :
    (ofLetter w).allows s = decide (Kind.merge s (Tree.leaf.state w) = .zero) := by
  fin_cases w <;> cases s <;> rfl

/-- The attaching-edge test is already implied by either accepted child test. -/
theorem allows_initial (a b : Packet) :
    (merge a b).allows .e = true ↔ a.allows b.kind = true ∧ b.allows a.kind = true := by
  cases a <;> cases b <;> decide

theorem allows_implies_zero (a : Packet) (s : Kind) (h : a.allows s = true) :
    Kind.merge s a.kind = .zero := by
  cases a <;> cases s <;> simp [allows, kind, Kind.merge] at h ⊢

theorem eleven_states : Fintype.card Packet = 11 := by decide

/-- Acceptance is unchanged by swapping the two sides of the reference edge. -/
theorem accepts_swap (a b : Packet) :
    (merge a b).allows .e = (merge b a).allows .e := by
  cases a <;> cases b <;> rfl

/-- Acceptance is unchanged when the reference root crosses one internal vertex. -/
theorem accepts_rotation (a b c : Packet) :
    (merge (merge a b) c).allows .e = (merge a (merge b c)).allows .e := by
  cases a <;> cases b <;> cases c <;> rfl

end Packet

namespace Tree

theorem packet_kind (t : Tree) (w : t.Word) : (t.packet w).kind = t.state w := by
  induction t with
  | leaf => exact Packet.kind_ofLetter w
  | fork l r il ir => simp only [packet, Packet.kind_merge, il, ir, state]

/-- Exact semantics for every actual outside component, with all word
coordinates carried through the explicit rerooting equivalences. -/
theorem edgeViews_zero_iff (t c : Tree) (w : t.Word) (x : c.Word) :
    (∀ v ∈ t.edgeViews c, v.shape.state (v.relabel (w,x)) = .zero) ↔
      (t.packet w).allows (c.state x) = true := by
  induction t generalizing c with
  | leaf =>
      simp only [edgeViews, List.forall_mem_singleton]
      change Kind.merge (Tree.leaf.state w) (c.state x) = .zero ↔
        (Packet.ofLetter (show Letter from w)).allows (c.state x) = true
      rw [Packet.allows_ofLetter, decide_eq_true_eq, Kind.merge_comm]
  | fork l r il ir =>
      simp only [edgeViews, List.forall_mem_append, List.forall_mem_singleton, List.forall_mem_map,
        RootView.identity, RootView.trans, RootView.left, RootView.right]
      change ((((l.fork r).fork c).state (w,x) = .zero ∧
          (∀ v ∈ l.edgeViews (r.fork c), v.shape.state (v.relabel (w.1,(w.2,x))) = .zero)) ∧
          (∀ v ∈ r.edgeViews (l.fork c), v.shape.state (v.relabel (w.2,(w.1,x))) = .zero)) ↔ _
      rw [il (r.fork c) w.1 (w.2,x), ir (l.fork c) w.2 (w.1,x)]
      simp [packet, Packet.allows_merge, packet_kind, state, Kind.merge_comm, and_assoc]

/-- The packet accepts E exactly for words vanishing for every edge root. -/
theorem rootViews_zero_iff (t : Tree) (w : t.Word) :
    (∀ v ∈ t.rootViews, v.shape.state (v.relabel w) = .zero) ↔
      (t.packet w).allows .e = true := by
  cases t with
  | leaf =>
      simp only [rootViews, List.forall_mem_singleton]
      change Tree.leaf.state w = .zero ↔ (Packet.ofLetter (show Letter from w)).allows .e = true
      fin_cases w <;> decide +kernel
  | fork l r =>
      simp only [rootViews, List.forall_mem_append, List.forall_mem_map, RootView.trans, RootView.swap]
      change ((∀ v ∈ l.edgeViews r, v.shape.state (v.relabel (w.1,w.2)) = .zero) ∧
        (∀ v ∈ r.edgeViews l, v.shape.state (v.relabel (w.2,w.1)) = .zero)) ↔ _
      rw [edgeViews_zero_iff l r w.1 w.2, edgeViews_zero_iff r l w.2 w.1]
      simp only [packet, Packet.allows_initial, packet_kind]

/-- Literal probability moments commute with each root view's leaf bijection. -/
theorem view_moment_as_patterns (t : Tree) (v : t.RootView)
    (d : v.shape.Decor Params) (w : t.Word) (i : Letter) :
    toStates (v.shape.runUnstem operator d (v.relabel w)) i =
      ∑ x, t.observation w x * v.shape.patternUnstem d (v.relabel x) i := by
  rw [unstem_moment_as_patterns]
  symm
  apply Fintype.sum_equiv v.relabel
  intro x
  rw [v.observation_eq]

/-- Exact conversion of a common leaf-pattern relation at any actual root view. -/
theorem view_relation (t : Tree) (v : t.RootView) (a : t.Word → ℝ)
    (d : v.shape.Decor Params) (i : Letter) :
    (∑ x, t.observableMap a x * v.shape.patternUnstem d (v.relabel x) i) =
      ∑ z, a (v.relabel.symm z) * toStates (v.shape.runUnstem operator d z) i := by
  calc
    _ = ∑ w, a w * (∑ x, t.observation w x *
        v.shape.patternUnstem d (v.relabel x) i) := by
      change (∑ x, (∑ w, a w * t.observation w x) *
        v.shape.patternUnstem d (v.relabel x) i) = _
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = ∑ w, a w * toStates (v.shape.runUnstem operator d (v.relabel w)) i := by
      simp_rw [← view_moment_as_patterns]
    _ = _ := by
      apply Fintype.sum_equiv v.relabel
      intro w
      simp

/-- The intersection of literal probability-model annihilators is a common
coordinate subspace, because the observable transform is root-independent. -/
theorem weak_model_iff (t : Tree) (a : t.Word → ℝ) :
    t.observableMap a ∈ t.WeakInvariantSpace ↔
      ∀ v ∈ t.rootViews, ∀ w, v.shape.state (v.relabel w) ≠ .zero → a w = 0 := by
  change (∀ v ∈ t.rootViews, ∀ d, v.shape.allLabels Strict d → ∀ i,
    (∑ x, t.observableMap a x * v.shape.patternUnstem d (v.relabel x) i) = 0) ↔ _
  simp only [view_relation]
  constructor
  · intro h v hv
    have ho : v.shape.OrdinaryInvariant (fun z => a (v.relabel.symm z)) :=
      (ordinary_iff_nucleotide_relations v.shape _).mpr (h v hv)
    have hc := (ordinary_iff_coordinates v.shape _).mp ho
    intro w hw
    simpa only [Equiv.symm_apply_apply] using hc (v.relabel w) hw
  · intro h v hv
    have hc : ∀ z, v.shape.state z ≠ .zero → a (v.relabel.symm z) = 0 := by
      intro z hz
      exact h v hv (v.relabel.symm z) (by simpa using hz)
    have ho := (ordinary_iff_coordinates v.shape _).mpr hc
    exact (ordinary_iff_nucleotide_relations v.shape _).mp ho

theorem weak_coordinates_iff (t : Tree) (a : t.Word → ℝ) :
    t.observableMap a ∈ t.WeakInvariantSpace ↔
      ∀ w, (t.packet w).allows .e ≠ true → a w = 0 := by
  classical
  rw [weak_model_iff]
  constructor
  · intro h w hw
    have hn : ¬ (∀ v ∈ t.rootViews, v.shape.state (v.relabel w) = .zero) := by
      intro hz
      exact hw ((rootViews_zero_iff t w).mp hz)
    push_neg at hn
    obtain ⟨v,hv,hz⟩ := hn
    exact h v hv w hz
  · intro h v hv w hw
    apply h w
    intro ha
    exact hw ((rootViews_zero_iff t w).mpr ha v hv)

/-- The complete basis criterion stated directly for nucleotide-pattern coefficients. -/
theorem weak_pattern_basis (t : Tree) (f : t.Word → ℝ) :
    f ∈ t.WeakInvariantSpace ↔
      ∀ w, (t.packet w).allows .e ≠ true → t.inverseObservableMap f w = 0 := by
  have h := weak_coordinates_iff t (t.inverseObservableMap f)
  rw [observableMap_inverseObservableMap] at h
  exact h

def weakExtension (t : Tree) (f : t.weakWords → ℝ) : t.Word → ℝ :=
  fun w => if h : (t.packet w).allows .e = true then f ⟨w,h⟩ else 0

def weakInvariantEquiv (t : Tree) : t.WeakInvariantSpace ≃ₗ[ℝ] (t.weakWords → ℝ) where
  toFun f w := t.inverseObservableMap f.1 w.1
  invFun g := ⟨t.observableMap (t.weakExtension g), by
    apply (weak_coordinates_iff t _).mpr
    intro w hw
    simp [weakExtension, hw]⟩
  left_inv f := by
    apply Subtype.ext
    have he : t.weakExtension (fun w => t.inverseObservableMap f.1 w.1) =
        t.inverseObservableMap f.1 := by
      funext w
      by_cases hw : (t.packet w).allows .e = true
      · simp [weakExtension, hw]
      · have hz := (weak_pattern_basis t f.1).mp f.2 w hw
        simp [weakExtension, hw, hz]
    change t.observableMap (t.weakExtension (fun w => t.inverseObservableMap f.1 w.1)) = f.1
    rw [he, observableMap_inverseObservableMap]
  right_inv g := by
    funext w
    simp only [inverseObservableMap_observableMap]
    simp [weakExtension, w.2]
    rfl
  map_add' f g := by
    funext w
    exact congrFun (t.inverseObservableMap.map_add f.1 g.1) w.1
  map_smul' c f := by
    funext w
    exact congrFun (t.inverseObservableMap.map_smul c f.1) w.1

theorem weak_dimension_basis (t : Tree) :
    Module.finrank ℝ t.WeakInvariantSpace = Fintype.card t.weakWords := by
  rw [(weakInvariantEquiv t).finrank_eq, Module.finrank_fintype_fun_eq_card]

theorem sum_by_packet (t : Tree) (f : Packet → ℕ) :
    (∑ w : t.Word, f (t.packet w)) = ∑ q, t.packetCount q * f q := by
  classical
  simp only [packetCount, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  simp [ite_mul]

theorem packetCount_fork (l r : Tree) (q : Packet) :
    (Tree.fork l r).packetCount q = ∑ a : Packet, ∑ b : Packet,
      if Packet.merge a b = q then l.packetCount a * r.packetCount b else 0 := by
  calc
    _ = ∑ u : l.Word, ∑ v : r.Word,
        if Packet.merge (l.packet u) (r.packet v) = q then 1 else 0 := by
      change (∑ w : l.Word × r.Word, if Packet.merge (l.packet w.1) (r.packet w.2) = q then 1 else 0) = _
      rw [Fintype.sum_prod_type]
    _ = ∑ u : l.Word, ∑ b : Packet, r.packetCount b *
        (if Packet.merge (l.packet u) b = q then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro u hu
      exact sum_by_packet r (fun b : Packet => if Packet.merge (l.packet u) b = q then 1 else 0)
    _ = ∑ a : Packet, l.packetCount a * (∑ b : Packet, r.packetCount b *
        (if Packet.merge a b = q then 1 else 0)) := by
      exact sum_by_packet l (fun a : Packet => ∑ b : Packet, r.packetCount b *
        (if Packet.merge a b = q then 1 else 0))
    _ = _ := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      split_ifs <;> simp

theorem packetCount_eq_recursive (t : Tree) (q : Packet) :
    t.packetCount q = t.recursivePackets q := by
  induction t generalizing q with
  | leaf => rfl
  | fork l r il ir => simp only [packetCount_fork, recursivePackets, il, ir]

theorem card_weakWords (t : Tree) :
    Fintype.card t.weakWords = ∑ q : Packet,
      if q.allows .e = true then t.packetCount q else 0 := by
  classical
  change Fintype.card {w : t.Word // (t.packet w).allows .e = true} = _
  rw [Fintype.card_subtype, Finset.card_filter]
  have h := sum_by_packet t (fun q => if q.allows .e = true then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero] using h

/-- Exact general count of the full all-edge-rootings weak invariant intersection. -/
theorem weak_dimension_count (t : Tree) :
    Module.finrank ℝ t.WeakInvariantSpace = t.weakCount := by
  rw [weak_dimension_basis, card_weakWords]
  simp only [weakCount, packetCount_eq_recursive]

end Tree
end TransversionCount
