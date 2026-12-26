import GhostTransfer.Reconciliation

namespace GhostTransfer
noncomputable section
open scoped Classical
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

def geneTime (v : V) : ℚ :=
  if I.event v = .leaf then 2 * (I.maxDepth : ℚ) + 5 else 2 * (I.depth v : ℚ) + 2

def nodeTime : Node I → ℚ
  | .plant => -1
  | .crown => 0
  | .inner v => 2 * (I.depth v.val : ℚ) + 2 +
      if I.event v.val = .speciation then 0 else 1/2
  | .joint _ => 2 * (I.maxDepth : ℚ) + 4
  | .tip _ => 2 * (I.maxDepth : ℚ) + 5

def Inside (a : Arc I) (t : ℚ) : Prop := I.nodeTime (I.tail a) < t ∧ t < I.nodeTime (I.head a)

theorem inner_time_bounds (v : I.Inner) :
    2 * (I.depth v.val : ℚ) + 2 ≤ I.nodeTime (.inner v) ∧
    I.nodeTime (.inner v) ≤ 2 * (I.depth v.val : ℚ) + 5/2 := by
  unfold nodeTime
  split <;> constructor <;> linarith

theorem target_time_bound (s : S) :
    2 * (I.maxDepth : ℚ) + 4 ≤ I.nodeTime (I.leafTarget s) := by
  unfold leafTarget
  split <;> simp only [nodeTime] <;> linarith

theorem attachment_time_lt {v : V} (hv : I.event v ≠ .leaf) :
    I.nodeTime (I.attachment v) < 2 * (I.depth v : ℚ) + 2 := by
  unfold attachment
  split
  · simp only [nodeTime]
    have hn : (0 : ℚ) ≤ I.depth v := by positivity
    linarith
  · rename_i h
    have hr : v ≠ I.root := fun hh => h (Or.inl hh)
    have hd : (I.depth (I.parent v) : ℚ) + 1 ≤ I.depth v := by
      exact_mod_cast (Nat.succ_le_of_lt (I.parent_depth v hr))
    have hb := (I.inner_time_bounds ⟨I.parent v, I.parent_internal hr⟩).2
    linarith

theorem arc_dated (a : Arc I) : I.nodeTime (I.tail a) < I.nodeTime (I.head a) := by
  cases a with
  | stem => norm_num [tail, head, nodeTime]
  | terminal s => simp only [tail, head, nodeTime]; linarith
  | ghost t =>
    have hp := (I.inner_time_bounds
      ⟨I.parent t.val, I.parent_internal (I.transferred_ne_root t.property)⟩).2
    have hm : (I.depth (I.parent t.val) : ℚ) ≤ I.maxDepth := by exact_mod_cast I.depth_le_max _
    have ht := I.target_time_bound (I.species (I.ghostLeaf t))
    change I.nodeTime (.inner _) < I.nodeTime (I.leafTarget _)
    linarith
  | original v =>
    by_cases hv : I.event v = .leaf
    · have ht := I.target_time_bound (I.species v)
      simp only [tail, head, target, dif_pos hv]
      unfold attachment
      split
      · simp only [nodeTime]
        have hm : (0 : ℚ) ≤ I.maxDepth := by positivity
        linarith
      · rename_i h
        have hr : v ≠ I.root := fun hh => h (Or.inl hh)
        have hp := (I.inner_time_bounds ⟨I.parent v, I.parent_internal hr⟩).2
        have hm : (I.depth (I.parent v) : ℚ) ≤ I.maxDepth := by exact_mod_cast I.depth_le_max _
        linarith
    · have h1 := I.attachment_time_lt hv
      have h2 := (I.inner_time_bounds ⟨v, hv⟩).1
      simpa only [tail, head, target, dif_neg hv] using lt_of_lt_of_le h1 h2

theorem gene_edge_dated {u v : V} (hr : v ≠ I.root) (hp : I.parent v = u) :
    I.geneTime u < I.geneTime v := by
  have hui : I.event u ≠ .leaf := by rw [← hp]; exact I.parent_internal hr
  have hd : (I.depth u : ℚ) + 1 ≤ I.depth v := by
    rw [← hp]
    exact_mod_cast (Nat.succ_le_of_lt (I.parent_depth v hr))
  have hm : (I.depth u : ℚ) ≤ I.maxDepth := by exact_mod_cast I.depth_le_max u
  unfold geneTime
  rw [if_neg hui]
  split <;> linarith

theorem event_inside {v : V} (hv : I.event v ≠ .leaf)
    (hs : I.event v ≠ .speciation) : I.Inside (.original v) (I.geneTime v) := by
  have hl := I.attachment_time_lt hv
  constructor
  · simpa [tail, geneTime, hv] using hl
  · norm_num [head, target, hv, nodeTime, hs, geneTime]

theorem speciation_time {v : V} (hv : I.event v = .speciation) :
    I.geneTime v = I.nodeTime (I.phead (I.place v)) := by
  simp [geneTime, place, hv, phead, nodeTime]

theorem leaf_time (v : I.Leaf) :
    I.geneTime v.val = I.nodeTime (.tip (I.species v.val)) := by
  simp [geneTime, v.property, nodeTime]

theorem transfer_landing_overlap (v : I.Transfer) :
    I.Inside (.original (I.parent v.val)) (I.geneTime (I.parent v.val)) ∧
    I.Inside (.original v.val) (I.geneTime (I.parent v.val)) := by
  have hr := I.transferred_ne_root v.property
  have hu := I.transfer_source v.val v.property
  have hui : I.event (I.parent v.val) ≠ .leaf := by simp [hu]
  have hus : I.event (I.parent v.val) ≠ .speciation := by simp [hu]
  refine ⟨I.event_inside hui hus, ?_, ?_⟩
  · have hc : I.attachment v.val = .crown := (I.attachment_crown v.val).mpr (Or.inr v.property)
    simp only [tail, hc, nodeTime, geneTime, if_neg hui]
    have hn : (0 : ℚ) ≤ I.depth (I.parent v.val) := by positivity
    linarith
  · have hm : (I.depth (I.parent v.val) : ℚ) ≤ I.maxDepth := by exact_mod_cast I.depth_le_max _
    have hd : (I.depth (I.parent v.val) : ℚ) + 1 ≤ I.depth v.val := by
      exact_mod_cast (Nat.succ_le_of_lt (I.parent_depth v.val hr))
    by_cases hv : I.event v.val = .leaf
    · have ht := I.target_time_bound (I.species v.val)
      simp only [geneTime, if_neg hui, head, target, dif_pos hv]
      linarith
    · have ht := (I.inner_time_bounds ⟨v.val, hv⟩).1
      simp only [geneTime, if_neg hui, head, target, dif_neg hv]
      linarith

structure ReconciliationValid : Prop where
  leaves : ∀ v : I.Leaf, I.place v.val = .inl (.tip (I.species v.val))
  speciations : ∀ u, I.event u = .speciation →
    ∃ v w, I.VEdge u v ∧ I.VEdge u w ∧
      I.Fork (I.phead (I.place u)) (I.phead (I.place v)) (I.phead (I.place w))
  arcs : ∀ v, I.event v ≠ .leaf → I.event v ≠ .speciation → I.place v = .inr (.original v)
  ancestry : ∀ u v, Relation.TransGen I.VEdge u v →
    I.PReach (I.place u) (I.place v) ∧ I.place u ≠ I.place v
  transfers : ∀ v : I.Transfer,
    ¬ I.PReach (I.place (I.parent v.val)) (I.place v.val) ∧
    ¬ I.PReach (I.place v.val) (I.place (I.parent v.val))
  species_dates : ∀ a, I.nodeTime (I.tail a) < I.nodeTime (I.head a)
  gene_dates : ∀ u v, v ≠ I.root → I.parent v = u → I.geneTime u < I.geneTime v
  spec_dates : ∀ v, I.event v = .speciation → I.geneTime v = I.nodeTime (I.phead (I.place v))
  leaf_dates : ∀ v : I.Leaf, I.geneTime v.val = I.nodeTime (.tip (I.species v.val))
  arc_dates : ∀ v, I.event v ≠ .leaf → I.event v ≠ .speciation → I.Inside (.original v) (I.geneTime v)
  landing_dates : ∀ v : I.Transfer,
    I.Inside (.original (I.parent v.val)) (I.geneTime (I.parent v.val)) ∧
    I.Inside (.original v.val) (I.geneTime (I.parent v.val))

theorem reconciliation_valid (H : I.Observed) : I.ReconciliationValid :=
  { leaves := I.place_leaf
    speciations := fun _ h => I.speciation_reconciliation H h
    arcs := fun v hv hs => by simp [place, hv, hs]
    ancestry := fun _ _ h => I.vertical_ancestry h
    transfers := I.transfer_incomparable H
    species_dates := I.arc_dated
    gene_dates := fun _ _ h p => I.gene_edge_dated h p
    spec_dates := fun _ h => I.speciation_time h
    leaf_dates := I.leaf_time
    arc_dates := fun _ h s => I.event_inside h s
    landing_dates := I.transfer_landing_overlap }

theorem universal_extension (H : I.Observed) :
    I.NetworkValid ∧ I.ReconciliationValid ∧
    Fintype.card I.Repeated ≤ Fintype.card S ∧
    I.graphReticulation = Fintype.card I.Leaf + Fintype.card I.Transfer - Fintype.card S :=
  ⟨I.network_valid H, I.reconciliation_valid H, I.hybrid_bound, I.graph_reticulation_exact⟩

end
end GhostTransfer
