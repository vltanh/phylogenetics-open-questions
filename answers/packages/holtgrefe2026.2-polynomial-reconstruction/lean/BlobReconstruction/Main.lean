import BlobReconstruction.Defs

namespace BlobReconstruction

/-- Section 2. A largest restriction retains all reticulations once one candidate
    triple contains a crucial set. Strict loss excludes all noncrucial seeds. -/
theorem maximum_triple_is_crucial {α : Type*} [DecidableEq α]
    (triples : Finset (Finset α)) (count : Finset α → ℕ) (full : ℕ)
    (crucial : Finset α → Prop) (seed : Finset α)
    (hseed : seed ∈ triples)
    (hmax : ∀ t ∈ triples, count t ≤ count seed)
    (hfull : ∃ t ∈ triples, count t = full)
    (hloss : ∀ t ∈ triples, ¬ crucial t → count t < full) :
    crucial seed := by
  obtain ⟨t, ht, hcount⟩ := hfull
  by_contra hbad
  exact (hloss seed hseed hbad).not_ge (hcount ▸ hmax t ht)

/-- Lemma 2. A new subdivision vertex permits precisely the two local
    orientation patterns used for inverse leaf deletion. -/
theorem suppress_inserted_leaf (edges : Finset Edge) (atEdge : Edge) (w x : ℕ)
    (hin : atEdge ∈ edges)
    (hfresh : ∀ e ∈ edges, match e with
      | .undirected a b => w ≠ a ∧ w ≠ b ∧ x ≠ a ∧ x ≠ b
      | .arc a b => w ≠ a ∧ w ≠ b ∧ x ≠ a ∧ x ≠ b)
    (_hnew : w ≠ x) :
    suppressInsertion (insertedEdges edges atEdge w x) atEdge w x = edges := by
  have absent (u : ℕ) : link w u ∉ edges := by
    intro h
    have hf := hfresh _ h
    simp only [link] at hf
    change w ≠ min w u ∧ w ≠ max w u ∧ _ at hf
    omega
  have opposite (u : ℕ) : link u w ∉ edges := by
    simpa only [link, min_comm u w, max_comm u w] using absent u
  have directed (u : ℕ) : Edge.arc w u ∉ edges := by
    intro h
    exact (hfresh _ h).1 rfl
  have cancel (a b c : Edge) (ha : a ∉ edges) (hb : b ∉ edges) (hc : c ∉ edges) :
      insert atEdge ((((insert a (insert b (insert c (edges.erase atEdge)))).erase a).erase b).erase c)
        = edges := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_erase]
    grind
  cases atEdge with
  | undirected a b => exact cancel _ _ _ (absent x) (opposite a) (absent b)
  | arc a b => exact cancel _ _ _ (absent x) (opposite a) (directed b)

/-- Section 2. The encoding theorem is abstracted as a distinguishing query
    on the full prefix. Agreement on the old prefix forces the new leaf in it. -/
theorem distinguishing_query_uses_new_leaf {α β : Type*} [DecidableEq α]
    (old : Finset α) (newLeaf : α) (q : ℕ)
    (first second : Finset α → β)
    (hold : ∀ s ⊆ old, s.card = q → first s = second s)
    (hdist : ∃ s ⊆ insert newLeaf old, s.card = q ∧ first s ≠ second s) :
    ∃ s ⊆ insert newLeaf old, s.card = q ∧ newLeaf ∈ s ∧ first s ≠ second s := by
  obtain ⟨s, hs, hq, hne⟩ := hdist
  refine ⟨s, hs, hq, ?_, hne⟩
  by_contra hn
  apply hne
  apply hold s _ hq
  intro a ha
  rcases Finset.mem_insert.mp (hs ha) with rfl|h
  · exact (hn ha).elim
  · exact h

/-- Section 2. Filtering with a distinguishing answer retains the true
    candidate and drops the cardinality. -/
theorem elimination_preserves_truth {C O : Type*} [DecidableEq C] [DecidableEq O]
    (survivors : Finset C) (observe : C → O) (truth wrong : C)
    (htruth : truth ∈ survivors) (hwrong : wrong ∈ survivors)
    (hdist : observe wrong ≠ observe truth) :
    truth ∈ survivors.filter (fun c => observe c = observe truth) ∧
    (survivors.filter (fun c => observe c = observe truth)).card < survivors.card := by
  refine ⟨Finset.mem_filter.mpr ⟨htruth, rfl⟩, Finset.card_lt_card ?_⟩
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  exact hdist (Finset.mem_filter.mp (h hwrong)).2

/-- Section 3. A bounded-degree piece has quadratic level-two cost and
    cubic level-three cost, including seed acquisition and all eliminations. -/
theorem piece_budget_bounds (d : ℕ) :
    pieceBudget 4 d ≤ 10 * (d + 1)^2 ∧
    pieceBudget 5 d ≤ 10 * (d + 1)^3 := by
  have hsum : insertionBudget d = d^2 + 5*d := by
    unfold insertionBudget
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have two : (d - 1).choose 2 ≤ d^2 :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have three := Nat.choose_le_pow d 3
  simp only [pieceBudget, ↓reduceIte, show (5 : ℕ) ≠ 4 by decide, hsum]
  constructor <;> nlinarith

/-- Section 3. Summing the per-piece bounds preserves the global exponent. -/
theorem sum_of_degree_powers (degrees : List ℕ) (p : ℕ) (hp : p > 0) :
    (degrees.map (fun d => d^p)).sum ≤ (degrees.sum)^p := by
  induction degrees with
  | nil => simp [zero_pow (Nat.ne_of_gt hp)]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left ih _).trans
      (pow_add_pow_le (Nat.zero_le a) (Nat.zero_le xs.sum) (Nat.ne_of_gt hp))

/-- Section 3. An injective assignment of labelled trees to fixed-length
    padded oracle transcripts requires sufficient decision-tree capacity. -/
theorem transcript_count_bound
    (objects outcomes calls : ℕ)
    (encode : Fin objects → (Fin calls → Fin outcomes))
    (hinj : Function.Injective encode) :
    objects ≤ transcriptCapacity outcomes calls := by
  simpa [transcriptCapacity] using Fintype.card_le_of_injective encode hinj

/-- A tree of distinguishing queries identifies every candidate up to the
    equivalence guaranteed by the encoding theorem. The same tree serves
    every possible true candidate. -/
theorem adaptive_query_tree {C Q O : Type*} (candidates : Finset C)
    (nonempty : candidates.Nonempty) (observe : C → Q → O)
    (equiv : C → C → Prop)
    (encodes : ∀ a ∈ candidates, ∀ b ∈ candidates,
      (∀ q, observe a q = observe b q) → equiv a b) :
    ∃ tree : Strategy C Q O, tree.within (candidates.card - 1) ∧
      ∀ c ∈ candidates, tree.output (observe c) ∈ candidates ∧
        equiv (tree.output (observe c)) c := by
  classical
  have build (k : ℕ) (live : Finset C) (hs : live ⊆ candidates)
      (hn : live.Nonempty) (budget : live.card ≤ k + 1) :
      ∃ tree : Strategy C Q O, tree.within k ∧
        ∀ c ∈ live, tree.output (observe c) ∈ live ∧ equiv (tree.output (observe c)) c := by
    induction k generalizing live with
    | zero =>
      obtain ⟨a, ha⟩ := hn
      refine ⟨.done a, trivial, fun b hb => ⟨ha, encodes a (hs ha) b (hs hb) ?_⟩⟩
      have : a = b := Finset.card_le_one.mp budget a ha b hb
      simp [this]
    | succ k ih =>
      obtain ⟨a, ha⟩ := hn
      by_cases all : ∀ b ∈ live, ∀ q, observe a q = observe b q
      · exact ⟨.done a, trivial, fun b hb => ⟨ha, encodes a (hs ha) b (hs hb) (all b hb)⟩⟩
      push Not at all
      obtain ⟨b, hb, q, hd⟩ := all
      let group (o : O) := live.filter (fun c => observe c q = o)
      have next (o : O) : ∃ tree : Strategy C Q O, tree.within k ∧
          ∀ c ∈ group o, tree.output (observe c) ∈ live ∧ equiv (tree.output (observe c)) c := by
        by_cases good : (group o).Nonempty
        · have sub : group o ⊆ live := Finset.filter_subset _ _
          have drop : (group o).card < live.card := by
            apply Finset.card_lt_card
            exact ⟨sub, fun h => hd ((Finset.mem_filter.mp (h ha)).2.trans
              (Finset.mem_filter.mp (h hb)).2.symm)⟩
          obtain ⟨t, ht, ht'⟩ := ih _ (sub.trans hs) good (by omega)
          exact ⟨t, ht, fun c hc => ⟨sub (ht' c hc).1, (ht' c hc).2⟩⟩
        · exact ⟨.done a, trivial, fun c hc => (good ⟨c, hc⟩).elim⟩
      choose t ht valid using next
      refine ⟨.ask q t, ht, fun c hc => ?_⟩
      exact valid (observe c q) c (Finset.mem_filter.mpr ⟨hc, rfl⟩)
  exact build _ candidates (Finset.Subset.refl _) nonempty (by omega)

end BlobReconstruction
