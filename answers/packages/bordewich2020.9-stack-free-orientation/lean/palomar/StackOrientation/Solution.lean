module
public import StackOrientation.Results
public noncomputable section

namespace StackOrientationChallenge
open StackOrientation

theorem prefix_bound {G : Graph} {e : Arc} {r : ℕ} {A : Finset Arc}
    (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hA : oriented (split G e r) r A) {P : Finset ℕ} (hP : Ideal A P) :
    cut A P ≤ (leaves G).card + reticLeaves (split G e r) A + «stacks» A := by
  exact StackOrientation.prefix_bound hG he hr hA hP

theorem path_bound {G : Graph} {e : Arc} {r : ℕ} {A : Finset Arc}
    (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hA : oriented (split G e r) r A) :
    ∃ T, Valid (split G e r) T ∧ PathShape T ∧
      WidthLE T ((leaves G).card + reticLeaves (split G e r) A + «stacks» A) := by
  exact StackOrientation.path_bound hG he hr hA

theorem input_width {G : Graph} {r s : ℕ} (hG : Binary G)
    (hr : r ∉ G.vertices) (h : Admits G r s) :
    ∃ T, Valid G T ∧ WidthLE T (2 * (leaves G).card + s) := by
  exact StackOrientation.input_width hG hr h

theorem sharp_cut (L : ℕ) (hL : 2 ≤ L) :
    ∃ (G : Graph) (e : Arc) (r : ℕ) (A : Finset Arc) (P : Finset ℕ),
      Binary G ∧ (leaves G).card = L ∧ e ∈ G.edges ∧ r ∉ G.vertices ∧
      oriented (split G e r) r A ∧ «stacks» A = 0 ∧ Ideal A P ∧ cut A P = 2*L := by
  exact StackOrientation.sharp_cut L hL

theorem strip_level (t : ℕ) (ht : 0 < t) :
    ∃ (G : Graph) (r : ℕ), Binary G ∧ (leaves G).card = 2 ∧
      r ∉ G.vertices ∧ Admits G r 0 ∧ HasLevel G (2*t) := by
  exact StackOrientation.strip_level t ht

theorem compatible_cost_iff {G : Graph} {e : Arc} {r : ℕ} {T : Decomp}
    (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hT : Valid (split G e r) T) (c : ℕ) :
    (∃ S, Compatible (split G e r) r T S ∧ familyCost (split G e r) T S = c) ↔
      ∃ A, oriented (split G e r) r A ∧ «stacks» A = c := by
  exact StackOrientation.compatible_cost_iff hG he hr hT c

theorem table_exact {G : Graph} {e : Arc} {r : ℕ} {T : Decomp}
    (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hT : Valid (split G e r) T) (c : ℕ) :
    (∃ s, TableReach (split G e r) r T T.count 0 s c) ↔
      ∃ A, oriented (split G e r) r A ∧ «stacks» A = c := by
  exact StackOrientation.table_exact hG he hr hT c

theorem state_bound {G : Graph} {e : Arc} {r : ℕ} (hG : Binary G)
    (he : e ∈ G.edges) (hr : r ∉ G.vertices) (B : Finset ℕ)
    (hB : B ⊆ (split G e r).vertices) :
    {s : State | Fits (split G e r) r B s}.Finite ∧
    {s : State | Fits (split G e r) r B s}.ncard ≤ B.card.factorial * 6^B.card := by
  exact StackOrientation.state_bound hG he hr B hB

theorem all_root_tables {G : Graph} {r s : ℕ} (hG : Binary G)
    (hr : r ∉ G.vertices) (T : Arc → Decomp)
    (hT : ∀ e ∈ G.edges, Valid (split G e r) (T e)) :
    Admits G r s ↔ ∃ e ∈ G.edges, ∃ c ≤ s, ∃ st,
      TableReach (split G e r) r (T e) (T e).count 0 st c := by
  exact StackOrientation.all_root_tables hG hr T hT

end StackOrientationChallenge
