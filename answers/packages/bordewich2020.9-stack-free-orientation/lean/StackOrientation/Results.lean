module
public import StackOrientation.Join
public import StackOrientation.Ports
public import StackOrientation.Path
public import StackOrientation.Sharp
public import StackOrientation.Level
public import StackOrientation.Table
public import StackOrientation.Space
public section

namespace StackOrientation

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
