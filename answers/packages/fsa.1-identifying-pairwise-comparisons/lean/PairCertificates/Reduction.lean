import PairCertificates.Guards

namespace PairCertificates

universe u

/-- A finite simple graph given by a duplicate-free list of unordered edges.
The functions outside `i < count` are irrelevant padding. -/
structure EdgeData (V : Type u) [DecidableEq V] where
  count : ℕ
  left : ℕ → V
  right : ℕ → V
  endpoints_ne : ∀ i < count, left i ≠ right i
  pairs_injective : ∀ i < count, ∀ j < count,
    ({left i, right i} : Finset V) = {left j, right j} → i = j

variable {V : Type u} [DecidableEq V]

def graphEdges (G : EdgeData V) : Finset (Finset V) :=
  (Finset.range G.count).image (fun i => {G.left i, G.right i})

def graphTopics (G : EdgeData V) (i : ℕ) : Finset (DesignRow V) :=
  if i % 2 = 0 then baseQuery {G.left (i / 2), G.right (i / 2)}
    else insert DesignRow.backbone (baseQuery {G.left (i / 2), G.right (i / 2)})

def graphReps (G : EdgeData V) (i : ℕ) : DesignRow V :=
  if i % 2 = 0 then DesignRow.vertex (G.left (i / 2)) else DesignRow.backbone

def graphSupport (G : EdgeData V) := expandedSupport (graphTopics G) (graphReps G)

def graphGuards (G : EdgeData V) := guardQueries (graphReps G) (2 * G.count)

theorem graphEdges_card (G : EdgeData V) : (graphEdges G).card = G.count := by
  unfold graphEdges
  calc
    ((Finset.range G.count).image (fun i => {G.left i, G.right i})).card =
        (Finset.range G.count).card := Finset.card_image_of_injOn (by
          intro i hi j hj he
          exact G.pairs_injective i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) he)
    _ = G.count := Finset.card_range _

theorem graphEdge_card (G : EdgeData V) {e : Finset V} (he : e ∈ graphEdges G) :
    e.card = 2 := by
  rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
  simp [G.endpoints_ne i (Finset.mem_range.mp hi)]

theorem graph_topic_even (G : EdgeData V) (i : ℕ) :
    graphTopics G (2 * i) = baseQuery {G.left i, G.right i} := by
  simp [graphTopics]

theorem graph_topic_odd (G : EdgeData V) (i : ℕ) :
    graphTopics G (2 * i + 1) =
      insert DesignRow.backbone (baseQuery {G.left i, G.right i}) := by
  have hd : (2 * i + 1) / 2 = i := by omega
  have hm : (2 * i + 1) % 2 = 1 := by omega
  simp [graphTopics, hd, hm]

theorem graph_reps_mem (G : EdgeData V) : ∀ i, graphReps G i ∈ graphTopics G i := by
  intro i
  unfold graphReps graphTopics
  split_ifs <;> simp [baseQuery]

theorem graph_reps_nonconnector (G : EdgeData V) :
    ∀ i j, graphReps G i ≠ DesignRow.connector j := by
  intro i j
  unfold graphReps
  split_ifs <;> simp

theorem graph_reps_adjacent_ne (G : EdgeData V) : ∀ i, graphReps G i ≠ graphReps G (i + 1) := by
  intro i
  have hm : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hm with hm | hm
  · have hn : (i + 1) % 2 = 1 := by omega
    simp [graphReps, hm, hn]
  · have hn : (i + 1) % 2 = 0 := by omega
    simp [graphReps, hm, hn]

theorem graphGuards_card (G : EdgeData V) :
    (graphGuards G).card = 2 * (2 * G.count - 1) := by
  exact card_guardQueries _ (graph_reps_nonconnector G)
    (fun i _ => graph_reps_adjacent_ne G i)

theorem guards_subset_iff (p : ℕ → DesignRow V) (Q : Finset (DesignQuery V)) (k : ℕ) :
    guardQueries p k ⊆ Q ↔ ∀ i < k - 1,
      Queried Q (p i) (DesignRow.connector i) ∧ Queried Q (DesignRow.connector i) (p (i + 1)) := by
  constructor
  · intro h i hi
    constructor
    · exact h (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_range.mpr hi, rfl⟩))
    · exact h (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_range.mpr hi, rfl⟩))
  · intro h q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
      exact (h i (Finset.mem_range.mp hi)).1
    · rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
      exact (h i (Finset.mem_range.mp hi)).2

theorem graph_topics_iff (G : EdgeData V) (Q : Finset (DesignQuery V)) :
    (∀ i < 2 * G.count, SupportConnected (Queried Q) (graphTopics G i)) ↔
      baseQueries (graphEdges G) ⊆ Q ∧ ∀ e ∈ graphEdges G, ∃ v ∈ e, spoke v ∈ Q := by
  constructor
  · intro h
    have hbase : baseQueries (graphEdges G) ⊆ Q := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      have hei : ({G.left i, G.right i} : Finset V).card = 2 := by
        simp [G.endpoints_ne i (Finset.mem_range.mp hi)]
      apply (base_connected_iff Q hei).mp
      simpa only [graph_topic_even] using h (2 * i) (by
        have := Finset.mem_range.mp hi; omega)
    refine ⟨hbase, ?_⟩
    intro e he
    have hei := graphEdge_card G he
    have hb : baseQuery e ∈ Q := hbase (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    apply (triangle_connected_iff Q hei hb).mp
    rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
    simpa only [graph_topic_odd] using h (2 * i + 1) (by
      have := Finset.mem_range.mp hi; omega)
  · rintro ⟨hb, hc⟩ i hi
    have hj : i / 2 < G.count := by omega
    have he : ({G.left (i / 2), G.right (i / 2)} : Finset V) ∈ graphEdges G :=
      Finset.mem_image.mpr ⟨i / 2, Finset.mem_range.mpr hj, rfl⟩
    have hei := graphEdge_card G he
    have hq : baseQuery {G.left (i / 2), G.right (i / 2)} ∈ Q :=
      hb (Finset.mem_image.mpr ⟨_, he, rfl⟩)
    unfold graphTopics
    split_ifs
    · exact (base_connected_iff Q hei).mpr hq
    · exact (triangle_connected_iff Q hei hq).mpr (hc _ he)

theorem graph_identification_iff (G : EdgeData V) (hm : 0 < G.count)
    (Q : Finset (DesignQuery V)) :
    Identifies (incidenceData (6 * G.count - 2) (graphSupport G)) (Queried Q)
      (incidenceAlignment (6 * G.count - 2) (graphSupport G)) ↔
      FeasibleDesign (graphEdges G) (graphGuards G) Q := by
  have h := guarded_identification_iff (graphTopics G) (graphReps G) Q
    (by omega : 0 < 2 * G.count) (fun i _ => graph_reps_mem G i) (graph_reps_nonconnector G)
  have hn : 3 * (2 * G.count) - 2 = 6 * G.count - 2 := by omega
  rw [hn, graph_topics_iff, ← guards_subset_iff] at h
  simpa only [graphSupport, graphGuards, FeasibleDesign, and_assoc, and_left_comm, and_comm] using h

theorem identification_budget_iff [Fintype V] (G : EdgeData V) (hm : 0 < G.count) (k : ℕ) :
    (∃ Q : Finset (DesignQuery V),
      Identifies (incidenceData (6 * G.count - 2) (graphSupport G)) (Queried Q)
        (incidenceAlignment (6 * G.count - 2) (graphSupport G)) ∧
      Q.card ≤ 5 * G.count - 2 + k) ↔
      ∃ C : Finset V, Covers (graphEdges G) C ∧ C.card ≤ k := by
  have hsum : (graphEdges G).card + (graphGuards G).card = 5 * G.count - 2 := by
    rw [graphEdges_card, graphGuards_card]
    omega
  unfold graphGuards at hsum
  constructor
  · rintro ⟨Q, hQ, hbound⟩
    apply (design_budget_iff (graphEdges G)
      (guardQueries_isGuardFamily (graphReps G) (2 * G.count)) k).mp
    refine ⟨Q, (graph_identification_iff G hm Q).mp hQ, ?_⟩
    simpa only [hsum] using hbound
  · intro hC
    rcases (design_budget_iff (graphEdges G)
      (guardQueries_isGuardFamily (graphReps G) (2 * G.count)) k).mpr hC with ⟨Q, hQ, hbound⟩
    refine ⟨Q, (graph_identification_iff G hm Q).mpr hQ, ?_⟩
    simpa only [hsum] using hbound

theorem graph_canonical_identifies (G : EdgeData V) (hm : 0 < G.count)
    {C : Finset V} (hC : Covers (graphEdges G) C) :
    Identifies (incidenceData (6 * G.count - 2) (graphSupport G))
      (Queried (canonicalQueries (graphEdges G) (graphGuards G) C))
      (incidenceAlignment (6 * G.count - 2) (graphSupport G)) := by
  exact (graph_identification_iff G hm _).mpr (canonical_feasible _ hC)

theorem graph_canonical_card (G : EdgeData V) (hm : 0 < G.count) (C : Finset V) :
    (canonicalQueries (graphEdges G) (graphGuards G) C).card = 5 * G.count - 2 + C.card := by
  have hh : GuardFamily (graphGuards G) :=
    guardQueries_isGuardFamily (graphReps G) (2 * G.count)
  rw [card_canonicalQueries (graphEdges G) hh C,
    graphEdges_card, graphGuards_card]
  omega

def ProperQueries (Q : Finset (DesignQuery V)) : Prop := ∀ q ∈ Q, q.card = 2

theorem card_baseQuery (e : Finset V) : (baseQuery e).card = e.card := by
  exact Finset.card_image_of_injective e (by
    intro v w h
    cases h
    rfl)

theorem graph_canonical_proper (G : EdgeData V) (C : Finset V) :
    ProperQueries (canonicalQueries (graphEdges G) (graphGuards G) C) := by
  intro q hq
  rcases Finset.mem_union.mp hq with hf | hs
  · rcases Finset.mem_union.mp hf with hb | hg
    · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      rw [card_baseQuery]
      exact graphEdge_card G he
    · rcases Finset.mem_union.mp hg with hl | hr
      · rcases Finset.mem_image.mp hl with ⟨i, hi, rfl⟩
        simp [leftGuard, graph_reps_nonconnector]
      · rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
        have hne := Ne.symm (graph_reps_nonconnector G (i + 1) i)
        simp [rightGuard, hne]
  · rcases Finset.mem_image.mp hs with ⟨v, hv, rfl⟩
    simp [spoke]

theorem graph_topic_card (G : EdgeData V) {i : ℕ} (hi : i < 2 * G.count) :
    (graphTopics G i).card = 2 ∨ (graphTopics G i).card = 3 := by
  have hj : i / 2 < G.count := by omega
  have he : ({G.left (i / 2), G.right (i / 2)} : Finset V).card = 2 := by
    simp [G.endpoints_ne (i / 2) hj]
  unfold graphTopics
  split_ifs
  · left
    rw [card_baseQuery, he]
  · right
    rw [Finset.card_insert_of_notMem (backbone_not_mem_baseQuery _), card_baseQuery, he]

theorem graph_columns_small (G : EdgeData V) (hm : 0 < G.count)
    {i : ℕ} (hi : i < 6 * G.count - 2) :
    (graphSupport G i).card = 2 ∨ (graphSupport G i).card = 3 := by
  have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hmod with hmod | hmod | hmod
  · have hj : i / 3 < 2 * G.count := by omega
    simpa [graphSupport, expandedSupport, hmod] using graph_topic_card G hj
  · left
    simp [graphSupport, expandedSupport, hmod, graph_reps_nonconnector]
  · left
    have hne := Ne.symm (graph_reps_nonconnector G (i / 3 + 1) (i / 3))
    simp [graphSupport, expandedSupport, hmod, hne]

theorem proper_identification_budget_iff [Fintype V] (G : EdgeData V)
    (hm : 0 < G.count) (k : ℕ) :
    (∃ Q : Finset (DesignQuery V), ProperQueries Q ∧
      Identifies (incidenceData (6 * G.count - 2) (graphSupport G)) (Queried Q)
        (incidenceAlignment (6 * G.count - 2) (graphSupport G)) ∧
      Q.card ≤ 5 * G.count - 2 + k) ↔
      ∃ C : Finset V, Covers (graphEdges G) C ∧ C.card ≤ k := by
  constructor
  · rintro ⟨Q, hp, hi, hb⟩
    exact (identification_budget_iff G hm k).mp ⟨Q, hi, hb⟩
  · rintro ⟨C, hC, hb⟩
    refine ⟨canonicalQueries (graphEdges G) (graphGuards G) C,
      graph_canonical_proper G C, graph_canonical_identifies G hm hC, ?_⟩
    rw [graph_canonical_card G hm C]
    omega

end PairCertificates
