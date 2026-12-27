import GhostTransfer.Reconciliation

namespace GhostTransfer
noncomputable section
open scoped Classical
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

def geneTime (v : V) : ℚ :=
  if I.event v = .leaf then 2 * ((maxDepth I) : ℚ) + 5 else 2 * (I.depth v : ℚ) + 2

def nodeTime : Node I → ℚ
  | .plant => -1
  | .crown => 0
  | .inner v => 2 * (I.depth v.val : ℚ) + 2 +
      if I.event v.val = .speciation then 0 else 1/2
  | .joint _ => 2 * ((maxDepth I) : ℚ) + 4
  | .tip _ => 2 * ((maxDepth I) : ℚ) + 5

def Inside (a : Arc I) (t : ℚ) : Prop := (nodeTime I) ((tail I) a) < t ∧ t < (nodeTime I) ((head I) a)

theorem inner_time_bounds (v : (Inner I)) :
    2 * (I.depth v.val : ℚ) + 2 ≤ (nodeTime I) (.inner v) ∧
    (nodeTime I) (.inner v) ≤ 2 * (I.depth v.val : ℚ) + 5/2 := by
  rw [nodeTime]
  split <;> constructor <;> linarith

theorem target_time_bound (s : S) :
    2 * ((maxDepth I) : ℚ) + 4 ≤ (nodeTime I) ((leafTarget I) s) := by
  unfold leafTarget
  split <;> simp only [nodeTime] <;> linarith

theorem attachment_time_lt {v : V} (hv : I.event v ≠ .leaf) :
    (nodeTime I) ((attachment I) v) < 2 * (I.depth v : ℚ) + 2 := by
  unfold attachment
  split
  · simp only [nodeTime]
    have hn : (0 : ℚ) ≤ I.depth v := by positivity
    linarith
  · rename_i h
    have hr : v ≠ I.root := fun hh => h (Or.inl hh)
    have hd : (I.depth (I.parent v) : ℚ) + 1 ≤ I.depth v := by
      exact_mod_cast (Nat.succ_le_of_lt (I.parent_depth v hr))
    have hb := ((inner_time_bounds I) ⟨I.parent v, (parent_internal I) hr⟩).2
    linarith

theorem arc_dated (a : Arc I) : (nodeTime I) ((tail I) a) < (nodeTime I) ((head I) a) := by
  cases a with
  | stem => norm_num [tail, head, nodeTime]
  | terminal s => simp only [tail, head, nodeTime]; linarith
  | ghost t =>
    have hp := ((inner_time_bounds I)
      ⟨I.parent t.val, (parent_internal I) ((transferred_ne_root I) t.property)⟩).2
    have hm : (I.depth (I.parent t.val) : ℚ) ≤ (maxDepth I) := by exact_mod_cast (depth_le_max I) _
    have ht := (target_time_bound I) (I.species ((ghostLeaf I) t))
    change (nodeTime I) (.inner _) < (nodeTime I) ((leafTarget I) _)
    linarith
  | original v =>
    by_cases hv : I.event v = .leaf
    · have ht := (target_time_bound I) (I.species v)
      simp only [tail, head, target, dif_pos hv]
      unfold attachment
      split
      · rw [nodeTime]
        have hm : (0 : ℚ) ≤ (maxDepth I) := by positivity
        linarith
      · rename_i h
        have hr : v ≠ I.root := fun hh => h (Or.inl hh)
        have hp := ((inner_time_bounds I) ⟨I.parent v, (parent_internal I) hr⟩).2
        have hm : (I.depth (I.parent v) : ℚ) ≤ (maxDepth I) := by exact_mod_cast (depth_le_max I) _
        linarith
    · have h1 := (attachment_time_lt I) hv
      have h2 := ((inner_time_bounds I) ⟨v, hv⟩).1
      simpa only [tail, head, target, dif_neg hv] using lt_of_lt_of_le h1 h2

theorem gene_edge_dated {u v : V} (hr : v ≠ I.root) (hp : I.parent v = u) :
    (geneTime I) u < (geneTime I) v := by
  have hui : I.event u ≠ .leaf := by rw [← hp]; exact (parent_internal I) hr
  have hd : (I.depth u : ℚ) + 1 ≤ I.depth v := by
    rw [← hp]
    exact_mod_cast (Nat.succ_le_of_lt (I.parent_depth v hr))
  have hm : (I.depth u : ℚ) ≤ (maxDepth I) := by exact_mod_cast (depth_le_max I) u
  unfold geneTime
  rw [if_neg hui]
  split <;> linarith

theorem event_inside {v : V} (hv : I.event v ≠ .leaf)
    (hs : I.event v ≠ .speciation) : (Inside I) (.original v) ((geneTime I) v) := by
  have hl := (attachment_time_lt I) hv
  constructor
  · simpa [tail, geneTime, hv] using hl
  · norm_num [head, target, hv, nodeTime, hs, geneTime]

theorem speciation_time {v : V} (hv : I.event v = .speciation) :
    (geneTime I) v = (nodeTime I) ((phead I) ((place I) v)) := by
  simp [geneTime, place, hv, phead, nodeTime]

theorem leaf_time (v : (Leaf I)) :
    (geneTime I) v.val = (nodeTime I) (.tip (I.species v.val)) := by
  simp [geneTime, v.property, nodeTime]

theorem transfer_landing_overlap (v : (Transfer I)) :
    (Inside I) (.original (I.parent v.val)) ((geneTime I) (I.parent v.val)) ∧
    (Inside I) (.original v.val) ((geneTime I) (I.parent v.val)) := by
  have hr := (transferred_ne_root I) v.property
  have hu := I.transfer_source v.val v.property
  have hui : I.event (I.parent v.val) ≠ .leaf := by simp [hu]
  have hus : I.event (I.parent v.val) ≠ .speciation := by simp [hu]
  refine ⟨(event_inside I) hui hus, ?_, ?_⟩
  · have hc : (attachment I) v.val = .crown := ((attachment_crown I) v.val).mpr (Or.inr v.property)
    simp only [tail, hc, nodeTime, geneTime, if_neg hui]
    have hn : (0 : ℚ) ≤ I.depth (I.parent v.val) := by positivity
    linarith
  · have hm : (I.depth (I.parent v.val) : ℚ) ≤ (maxDepth I) := by exact_mod_cast (depth_le_max I) _
    have hd : (I.depth (I.parent v.val) : ℚ) + 1 ≤ I.depth v.val := by
      exact_mod_cast (Nat.succ_le_of_lt (I.parent_depth v.val hr))
    by_cases hv : I.event v.val = .leaf
    · have ht := (target_time_bound I) (I.species v.val)
      simp only [geneTime, if_neg hui, head, target, dif_pos hv]
      linarith
    · have ht := ((inner_time_bounds I) ⟨v.val, hv⟩).1
      simp only [geneTime, if_neg hui, head, target, dif_neg hv]
      linarith

structure ReconciliationValid : Prop where
  leaves : ∀ v : (Leaf I), (place I) v.val = .inl (.tip (I.species v.val))
  speciations : ∀ u, I.event u = .speciation →
    ∃ v w, (VEdge I) u v ∧ (VEdge I) u w ∧
      (Fork I) ((phead I) ((place I) u)) ((phead I) ((place I) v)) ((phead I) ((place I) w))
  arcs : ∀ v, I.event v ≠ .leaf → I.event v ≠ .speciation → (place I) v = .inr (.original v)
  ancestry : ∀ u v, Relation.TransGen (VEdge I) u v →
    (PReach I) ((place I) u) ((place I) v) ∧ (place I) u ≠ (place I) v
  transfers : ∀ v : (Transfer I),
    ¬ (PReach I) ((place I) (I.parent v.val)) ((place I) v.val) ∧
    ¬ (PReach I) ((place I) v.val) ((place I) (I.parent v.val))
  species_dates : ∀ a, (nodeTime I) ((tail I) a) < (nodeTime I) ((head I) a)
  gene_dates : ∀ u v, v ≠ I.root → I.parent v = u → (geneTime I) u < (geneTime I) v
  spec_dates : ∀ v, I.event v = .speciation → (geneTime I) v = (nodeTime I) ((phead I) ((place I) v))
  leaf_dates : ∀ v : (Leaf I), (geneTime I) v.val = (nodeTime I) (.tip (I.species v.val))
  arc_dates : ∀ v, I.event v ≠ .leaf → I.event v ≠ .speciation → (Inside I) (.original v) ((geneTime I) v)
  landing_dates : ∀ v : (Transfer I),
    (Inside I) (.original (I.parent v.val)) ((geneTime I) (I.parent v.val)) ∧
    (Inside I) (.original v.val) ((geneTime I) (I.parent v.val))

theorem reconciliation_valid (H : (Observed I)) : (ReconciliationValid I) :=
  { leaves := (place_leaf I)
    speciations := fun _ h => (speciation_reconciliation I) H h
    arcs := fun v hv hs => by simp [place, hv, hs]
    ancestry := fun _ _ h => (vertical_ancestry I) h
    transfers := (transfer_incomparable I) H
    species_dates := (arc_dated I)
    gene_dates := fun _ _ h p => (gene_edge_dated I) h p
    spec_dates := fun _ h => (speciation_time I) h
    leaf_dates := (leaf_time I)
    arc_dates := fun _ h s => (event_inside I) h s
    landing_dates := (transfer_landing_overlap I) }

theorem universal_extension (H : (Observed I)) :
    (NetworkValid I) ∧ (ReconciliationValid I) ∧
    Fintype.card (Repeated I) ≤ Fintype.card S ∧
    (graphReticulation I) = Fintype.card (Leaf I) + Fintype.card (Transfer I) - Fintype.card S :=
  ⟨(network_valid I) H, (reconciliation_valid I) H, (hybrid_bound I), (graph_reticulation_exact I)⟩

end
end GhostTransfer
