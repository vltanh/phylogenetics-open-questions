module

public import GalledPlanarity.GridDefs

@[expose] public section
namespace GalledPlanarityChallenge

open GalledPlanarity Finset

theorem treechild_support (N : Network) (root : rooted N)
    (treeChild : ∀ v ∈ N.graph.verts, (outs N.graph v).Nonempty →
      ∃ w ∈ outs N.graph v, (ins N.graph w).card = 1) : treeBased N := by
  sorry

theorem family_classes {G : Graph} (hg : undirected G) (hm : 2 ≤ G.verts.card) :
    let N := networkFrom G
    rooted N ∧ normal N ∧ temporal N ∧ treeBased N ∧ galled N := by
  sorry

theorem cone_minor (G : Graph) (validG : valid G) (vertices : G.verts.Nonempty) :
    minor (cone G) (networkFrom G).graph := by
  sorry

theorem roof_peak (e : Span) (he : e.1 + 4 ≤ e.2) :
    roof e (middle e) = peak e := by
  sorry

section
variable {E : Set Span} {e : Span} {x y : ℝ}

theorem above_bounds (he : e.1 + 4 ≤ e.2) (p : aboveBase E e x y) :
    e.1 < x ∧ x < e.2 ∧ roof e x ≤ y ∧ y ≤ peak e + 1 := by
  sorry

end

section
variable {E : Set Span} {e : Span} {f : Span}

theorem tilt_margin (hg : grid E) (ho : ordered E) (he : e ∈ E) (hf : f ∈ E)
    (hl : f.1 ≤ e.1) (hr : e.2 ≤ f.2) (hne : e ≠ f)
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (e.2 - e.1) / 2 + t ≤
      min (middle e + tilt E e * t - f.1) (f.2 - (middle e + tilt E e * t)) := by
  sorry

end

section
variable {E : Set Span} {e : Span} {f : Span} {x y : ℝ}

theorem nested_clearance (hg : grid E) (ho : ordered E) (he : e ∈ E) (hf : f ∈ E)
    (hl : f.1 ≤ e.1) (hr : e.2 ≤ f.2) (hne : e ≠ f) (p : aboveBase E e x y) :
    y < roof f x := by
  sorry

end

section
variable {e : Span} {f : Span} {x y : ℝ}

theorem alternating_cross (he : e.1 + 4 ≤ e.2) (hf : f.1 + 4 ≤ f.2)
    (h : e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) :
    ∃ x : ℝ, 0 < roof e x ∧ roof e x = roof f x := by
  sorry

end

theorem grid_criterion (E : Set Span) (hg : grid E) : separated E ↔ ordered E := by
  sorry

section
variable {E : Set Span} {e : Span} {x y : ℝ}

theorem stalk_clear {a d : ℝ} (hg : grid E) (he : e ∈ E) (hd : donor E a d)
    (p : stalk a d x y) (q : aboveBase E e x y) : False := by
  sorry

end

section
variable {E : Set Span} {x y : ℝ}

theorem stalk_unique {a b d r : ℝ} (ha : donor E a d) (hb : donor E b r)
    (hs : spaced a b) (p : stalk a d x y) (q : stalk b r x y) : a = b ∧ d = r := by
  sorry

end

section
variable {x y : ℝ}

theorem spoke_unique {a b : ℝ} (p : spoke a x y) (q : spoke b x y) : a = b := by
  sorry

end

section
variable {G : Graph} {p : ℕ → ℕ}

theorem span_grid (hg : valid G) (hr : row G p) : grid (spans G p) := by
  sorry

end

section
variable {G : Graph} {p : ℕ → ℕ} {i : ℕ}

theorem donor_tick (hg : valid G) (hr : row G p) (hi : i ∈ G.verts) {d : ℝ}
    (hd : tick G i d) : donor (spans G p) (place p i) d := by
  sorry

end

theorem drawing_criterion (G : Graph) (p : ℕ → ℕ) (hg : valid G) (hr : row G p) :
    clearRow G p ↔ ordered (spans G p) := by
  sorry

theorem drawing_box (G : Graph) (p : ℕ → ℕ) (hg : valid G) (hr : row G p)
    (s : Span) (hs : s ∈ spans G p) (x y : ℝ) (h : aboveBase (spans G p) s x y) :
    0 < x ∧ x < 4 * G.verts.card ∧ 0 < y ∧ y < 4 * G.verts.card := by
  sorry

theorem padded_minor (D : Network) : minor D.graph (padded D).graph := by
  sorry

theorem padded_acyclic {D : Network} (hD : acyclic D.graph) : acyclic (padded D).graph := by
  sorry

theorem pad_indegree (D : Network) (i : ℕ) :
    (ins (padded D).graph (idOf 0 i)).card = (ins D.graph i).card := by
  sorry

theorem pad_outdegree (D : Network) (i : ℕ) :
    (outs (padded D).graph (idOf 0 i)).card = (outs D.graph i).card := by
  sorry

section
variable {D : Network}

theorem pad_rooted (hd : rooted D) : rooted (padded D) := by
  sorry

end

theorem pad_normal (D : Network) : normal (padded D) := by
  sorry

section
variable {D : Network}

theorem pad_temporal (ha : acyclic D.graph) : temporal (padded D) := by
  sorry

end

section
variable {D : Network}

theorem pad_binary (hb : binary D) : binary (padded D) := by
  sorry

end

theorem padded_classes {D : Network} (hd : rooted D) : rooted (padded D) ∧ normal (padded D) ∧
    temporal (padded D) ∧ treeBased (padded D) ∧ (binary D → binary (padded D)) := by
  sorry

end GalledPlanarityChallenge
