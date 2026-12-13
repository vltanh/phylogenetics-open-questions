module
public import StackOrientation.Defs
public noncomputable section

namespace StackOrientation

theorem prefix_bound {G : Graph} {e : Arc} {r : ℕ} {A : Finset Arc}
    (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hA : oriented (split G e r) r A) {P : Finset ℕ} (hP : Ideal A P) :
    cut A P ≤ (leaves G).card + reticLeaves (split G e r) A + «stacks» A := by
  -- Weight reticulation outputs twice and telescope the sum of divergences.
  sorry

theorem path_bound {G : Graph} {e : Arc} {r : ℕ} {A : Finset Arc}
    (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hA : oriented (split G e r) r A) :
    ∃ T, Valid (split G e r) T ∧ PathShape T ∧
      WidthLE T ((leaves G).card + reticLeaves (split G e r) A + «stacks» A) := by
  -- Bags are the next vertex and the earlier endpoints of crossing edges.
  sorry

theorem input_width {G : Graph} {r s : ℕ} (hG : Binary G)
    (hr : r ∉ G.vertices) (h : Admits G r s) :
    ∃ T, Valid G T ∧ WidthLE T (2 * (leaves G).card + s) := by
  -- Replace the subdividing root in the path bags by an incident endpoint.
  sorry

theorem sharp_cut (L : ℕ) (hL : 2 ≤ L) :
    ∃ (G : Graph) (e : Arc) (r : ℕ) (A : Finset Arc) (P : Finset ℕ),
      Binary G ∧ (leaves G).card = L ∧ e ∈ G.edges ∧ r ∉ G.vertices ∧
      oriented (split G e r) r A ∧ «stacks» A = 0 ∧ Ideal A P ∧ cut A P = 2*L := by
  -- Replace terminal vertices of a binary scaffold by the cyclic two-parent layer.
  sorry

theorem strip_level (t : ℕ) (ht : 0 < t) :
    ∃ (G : Graph) (r : ℕ), Binary G ∧ (leaves G).card = 2 ∧
      r ∉ G.vertices ∧ Admits G r 0 ∧ HasLevel G (2*t) := by
  -- A chain of K₂,₂ layers joined by two disjoint edges has one nontrivial blob.
  sorry

theorem compatible_cost_iff {G : Graph} {e : Arc} {r : ℕ} {T : Decomp}
    (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hT : Valid (split G e r) T) (c : ℕ) :
    (∃ S, Compatible (split G e r) r T S ∧ familyCost (split G e r) T S = c) ↔
      ∃ A, oriented (split G e r) r A ∧ «stacks» A = c := by
  -- Glue local orders in each gap between shared vertices; each edge has one owner.
  sorry

theorem table_exact {G : Graph} {e : Arc} {r : ℕ} {T : Decomp}
    (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hT : Valid (split G e r) T) (c : ℕ) :
    (∃ s, TableReach (split G e r) r T T.count 0 s c) ↔
      ∃ A, oriented (split G e r) r A ∧ «stacks» A = c := by
  -- Induct over the decomposition. Child subtrees interact only in their separators.
  sorry

theorem state_bound {G : Graph} {e : Arc} {r : ℕ} (hG : Binary G)
    (he : e ∈ G.edges) (hr : r ∉ G.vertices) (B : Finset ℕ)
    (hB : B ⊆ (split G e r).vertices) :
    {s : State | Fits (split G e r) r B s}.Finite ∧
    {s : State | Fits (split G e r) r B s}.ncard ≤ B.card.factorial * 6^B.card := by
  -- Count bag orders and the at most six choices of a parent set at each vertex.
  sorry

theorem all_root_tables {G : Graph} {r s : ℕ} (hG : Binary G)
    (hr : r ∉ G.vertices) (T : Arc → Decomp)
    (hT : ∀ e ∈ G.edges, Valid (split G e r) (T e)) :
    Admits G r s ↔ ∃ e ∈ G.edges, ∃ c ≤ s, ∃ st,
      TableReach (split G e r) r (T e) (T e).count 0 st c := by
  constructor
  · rintro ⟨e, he, A, hA, hc⟩
    exact ⟨e, he, «stacks» A, hc, (table_exact hG he hr (hT e he) _).2 ⟨A,hA,rfl⟩⟩
  · rintro ⟨e, he, c, hc, st, hst⟩
    obtain ⟨A,hA,hc'⟩ := (table_exact hG he hr (hT e he) _).1 ⟨st,hst⟩
    exact ⟨e,he,A,hA,by simpa [hc'] using hc⟩

end StackOrientation
