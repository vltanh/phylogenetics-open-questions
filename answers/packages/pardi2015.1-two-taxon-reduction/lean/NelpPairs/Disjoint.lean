import NelpPairs.Defs

/-!
# Disjoint paths in a funnel-free network

`Br.disjoint_paths` gives the forward implication of Proposition 4 of S1 Text.
The induction measure uses the proper descendants of each starting vertex.
-/

namespace NelpPairs.Br

variable {n m : ℕ}

noncomputable def descendants (G : Graph n) (a : Vert n) : Finset (Vert n) := by
  classical
  exact Finset.univ.filter (Relation.TransGen (arc G) a)

theorem mem_descendants {G : Graph n} {a b : Vert n} :
    b ∈ descendants G a ↔ Relation.TransGen (arc G) a b := by
  classical
  simp [descendants]

theorem descendants_card_lt_of_path (N : Network n m) {a b : Vert n}
    (hab : Relation.TransGen (arc N.graph) a b) :
    (descendants N.graph b).card < (descendants N.graph a).card := by
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro c hc
    exact mem_descendants.mpr (hab.trans (mem_descendants.mp hc))
  · intro h
    exact N.acyclic b (mem_descendants.mp (h (mem_descendants.mpr hab)))

theorem descendants_card_lt (N : Network n m) {a b : Vert n} (hab : arc N.graph a b) :
    (descendants N.graph b).card < (descendants N.graph a).card :=
  descendants_card_lt_of_path N (.single hab)

theorem visited_cons {a b w : Vert n} {l : ℝ} {p : WeightedPath n} :
    visited a ((a, l, b) :: p) w ↔ a = w ∨ visited b p w := by
  simp [visited]

private theorem visited_descendant {G : Graph n} {a b w : Vert n} {p : WeightedPath n}
    (hp : follows G a b p) (hw : visited a p w) (hne : a ≠ w) :
    Relation.TransGen (arc G) a w := by
  induction p generalizing a with
  | nil => simp [visited, hne] at hw
  | cons e p ih =>
    rcases e with ⟨s, l, t⟩
    rw [follows] at hp
    rcases hp with ⟨rfl, hl, hp⟩
    have hat : arc G a t := ⟨l, hl⟩
    by_cases h : t = w
    · exact .single (h ▸ hat)
    exact .head hat (ih hp ((visited_cons.mp hw).resolve_left hne) h)

private def Tails (N : Network n m) (a b : Vert n) : Prop :=
  ∃ (x y : Fin m) (P Q : WeightedPath n), x ≠ y ∧
    follows N.graph a (N.labels x) P ∧ follows N.graph b (N.labels y) Q ∧
    ∀ w, visited a P w → ¬ visited b Q w

private theorem Tails.symm {N : Network n m} {a b : Vert n} (h : Tails N a b) :
    Tails N b a := by
  obtain ⟨x, y, P, Q, hxy, hP, hQ, hd⟩ := h
  exact ⟨y, x, Q, P, hxy.symm, hQ, hP, fun w hw hw' => hd w hw' hw⟩

private theorem tails_step (N : Network n m) (hFree : FunnelFree N)
    {a b : Vert n} (ha : a ∈ N.graph.vertices) (hb : b ∈ N.graph.vertices)
    (har : a ≠ N.graph.root) (hne : a ≠ b)
    (hle : (descendants N.graph b).card ≤ (descendants N.graph a).card)
    (ih : ∀ c, arc N.graph a c → c ≠ b → Tails N c b) :
    Tails N a b := by
  rcases hFree a ha har with h | ⟨c, d, hcd, hac, had⟩
  · have hzero : (descendants N.graph a).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨t, hat, _⟩ := Relation.TransGen.head'_iff.mp (mem_descendants.mp hw)
      exact h t hat
    have hs : Sink N.graph b := by
      intro w hw
      have hlt := descendants_card_lt N hw
      omega
    obtain ⟨x, hx⟩ := (N.leaves a).mp ⟨ha, h⟩
    obtain ⟨y, hy⟩ := (N.leaves b).mp ⟨hb, hs⟩
    refine ⟨x, y, [], [], ?_, by simpa [follows] using hx.symm,
      by simpa [follows] using hy.symm, ?_⟩
    · rintro rfl
      exact hne (hx.symm.trans hy)
    · simpa [visited] using hne.symm
  · obtain ⟨t, hat, htb⟩ : ∃ t, arc N.graph a t ∧ t ≠ b := by
      by_cases hc : c = b
      · exact ⟨d, had, hc ▸ hcd.symm⟩
      exact ⟨c, hac, hc⟩
    obtain ⟨x, y, P, Q, hxy, hP, hQ, hd⟩ := ih t hat htb
    obtain ⟨l, hl⟩ := hat
    refine ⟨x, y, (a, l, t) :: P, Q, hxy, ?_, hQ, ?_⟩
    · rw [follows]
      exact ⟨rfl, hl, hP⟩
    · intro w hw hw'
      rcases visited_cons.mp hw with rfl | ht
      · exact (not_lt_of_ge hle)
          (descendants_card_lt_of_path N (visited_descendant hQ hw' hne.symm))
      exact hd w ht hw'

/-- S1 Text, Proposition 4. Induct on the sum of the numbers of proper descendants,
advancing from the vertex with the larger number to a child distinct from the other vertex. -/
theorem disjoint_paths (N : Network n m) (hFree : FunnelFree N)
    {a b : Vert n} (ha : a ∈ N.graph.vertices) (hb : b ∈ N.graph.vertices)
    (har : a ≠ N.graph.root) (hbr : b ≠ N.graph.root) (hne : a ≠ b) :
    ∃ (x y : Fin m) (P Q : WeightedPath n), x ≠ y ∧
      follows N.graph a (N.labels x) P ∧ follows N.graph b (N.labels y) Q ∧
      ∀ w, visited a P w → ¬ visited b Q w := by
  change Tails N a b
  induction eq : (descendants N.graph a).card + (descendants N.graph b).card
      using Nat.strong_induction_on generalizing a b with
  | ind d ih =>
    rcases le_total (descendants N.graph b).card (descendants N.graph a).card with h | h
    · apply tails_step N hFree ha hb har hne h
      intro c hac hcb
      have hcr : c ≠ N.graph.root := fun e => N.noIncomingRoot a (e ▸ hac)
      have hlt := descendants_card_lt N hac
      exact ih _ (by omega) (N.arcEndpoints _ _ hac).2 hb hcr hbr hcb rfl
    · apply Tails.symm
      apply tails_step N hFree hb ha hbr hne.symm h
      intro c hbc hca
      have hcr : c ≠ N.graph.root := fun e => N.noIncomingRoot b (e ▸ hbc)
      have hlt := descendants_card_lt N hbc
      exact ih _ (by omega) (N.arcEndpoints _ _ hbc).2 ha hcr har hca rfl

end NelpPairs.Br
