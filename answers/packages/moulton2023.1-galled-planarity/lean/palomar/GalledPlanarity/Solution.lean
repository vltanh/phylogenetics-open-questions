module

public import GalledPlanarity

@[expose] public section
namespace GalledPlanarityChallenge

open GalledPlanarity Finset

theorem treechild_support (N : Network) (root : rooted N)
    (treeChild : ∀ v ∈ N.graph.verts, (outs N.graph v).Nonempty →
      ∃ w ∈ outs N.graph v, (ins N.graph w).card = 1) : treeBased N := by
  exact GalledPlanarity.treechild_support N root treeChild

theorem family_classes {G : Graph} (hg : undirected G) (hm : 2 ≤ G.verts.card) :
    let N := networkFrom G
    rooted N ∧ normal N ∧ temporal N ∧ treeBased N ∧ galled N := by
  exact GalledPlanarity.family_classes hg hm

theorem cone_minor (G : Graph) (validG : valid G) (vertices : G.verts.Nonempty) :
    minor (cone G) (networkFrom G).graph := by
  exact GalledPlanarity.cone_minor G validG vertices

theorem roof_peak (e : Span) (he : e.1 + 4 ≤ e.2) :
    roof e (middle e) = peak e := by
  exact GalledPlanarity.roof_peak e he

section
variable {E : Set Span} {e : Span} {x y : ℝ}

theorem above_bounds (he : e.1 + 4 ≤ e.2) (p : aboveBase E e x y) :
    e.1 < x ∧ x < e.2 ∧ roof e x ≤ y ∧ y ≤ peak e + 1 := by
  exact GalledPlanarity.above_bounds he p

end

section
variable {E : Set Span} {e : Span} {f : Span}

theorem tilt_margin (hg : grid E) (ho : ordered E) (he : e ∈ E) (hf : f ∈ E)
    (hl : f.1 ≤ e.1) (hr : e.2 ≤ f.2) (hne : e ≠ f)
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (e.2 - e.1) / 2 + t ≤
      min (middle e + tilt E e * t - f.1) (f.2 - (middle e + tilt E e * t)) := by
  exact GalledPlanarity.tilt_margin hg ho he hf hl hr hne t ht

end

section
variable {E : Set Span} {e : Span} {f : Span} {x y : ℝ}

theorem nested_clearance (hg : grid E) (ho : ordered E) (he : e ∈ E) (hf : f ∈ E)
    (hl : f.1 ≤ e.1) (hr : e.2 ≤ f.2) (hne : e ≠ f) (p : aboveBase E e x y) :
    y < roof f x := by
  exact GalledPlanarity.nested_clearance hg ho he hf hl hr hne p

end

section
variable {e : Span} {f : Span} {x y : ℝ}

theorem alternating_cross (he : e.1 + 4 ≤ e.2) (hf : f.1 + 4 ≤ f.2)
    (h : e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) :
    ∃ x : ℝ, 0 < roof e x ∧ roof e x = roof f x := by
  exact GalledPlanarity.alternating_cross he hf h

end

theorem grid_criterion (E : Set Span) (hg : grid E) : separated E ↔ ordered E := by
  exact GalledPlanarity.grid_criterion E hg

section
variable {E : Set Span} {e : Span} {x y : ℝ}

theorem stalk_clear {a d : ℝ} (hg : grid E) (he : e ∈ E) (hd : donor E a d)
    (p : stalk a d x y) (q : aboveBase E e x y) : False := by
  exact GalledPlanarity.stalk_clear hg he hd p q

end

section
variable {E : Set Span} {x y : ℝ}

theorem stalk_unique {a b d r : ℝ} (ha : donor E a d) (hb : donor E b r)
    (hs : spaced a b) (p : stalk a d x y) (q : stalk b r x y) : a = b ∧ d = r := by
  exact GalledPlanarity.stalk_unique ha hb hs p q

end

section
variable {x y : ℝ}

theorem spoke_unique {a b : ℝ} (p : spoke a x y) (q : spoke b x y) : a = b := by
  exact GalledPlanarity.spoke_unique p q

end

section
variable {G : Graph} {p : ℕ → ℕ}

theorem span_grid (hg : valid G) (hr : row G p) : grid (spans G p) := by
  exact GalledPlanarity.span_grid hg hr

end

section
variable {G : Graph} {p : ℕ → ℕ} {i : ℕ}

theorem donor_tick (hg : valid G) (hr : row G p) (hi : i ∈ G.verts) {d : ℝ}
    (hd : tick G i d) : donor (spans G p) (place p i) d := by
  exact GalledPlanarity.donor_tick hg hr hi hd

end

theorem drawing_criterion (G : Graph) (p : ℕ → ℕ) (hg : valid G) (hr : row G p) :
    clearRow G p ↔ ordered (spans G p) := by
  exact GalledPlanarity.drawing_criterion G p hg hr

theorem drawing_box (G : Graph) (p : ℕ → ℕ) (hg : valid G) (hr : row G p)
    (s : Span) (hs : s ∈ spans G p) (x y : ℝ) (h : aboveBase (spans G p) s x y) :
    0 < x ∧ x < 4 * G.verts.card ∧ 0 < y ∧ y < 4 * G.verts.card := by
  exact GalledPlanarity.drawing_box G p hg hr s hs x y h

theorem padded_minor (D : Network) : minor D.graph (padded D).graph := by
  exact GalledPlanarity.padded_minor D

theorem padded_acyclic {D : Network} (hD : acyclic D.graph) : acyclic (padded D).graph := by
  exact GalledPlanarity.padded_acyclic hD

theorem pad_indegree (D : Network) (i : ℕ) :
    (ins (padded D).graph (idOf 0 i)).card = (ins D.graph i).card := by
  exact GalledPlanarity.pad_indegree D i

theorem pad_outdegree (D : Network) (i : ℕ) :
    (outs (padded D).graph (idOf 0 i)).card = (outs D.graph i).card := by
  exact GalledPlanarity.pad_outdegree D i

section
variable {D : Network}

theorem pad_rooted (hd : rooted D) : rooted (padded D) := by
  exact GalledPlanarity.pad_rooted hd

end

theorem pad_normal (D : Network) : normal (padded D) := by
  exact GalledPlanarity.pad_normal D

section
variable {D : Network}

theorem pad_temporal (ha : acyclic D.graph) : temporal (padded D) := by
  exact GalledPlanarity.pad_temporal ha

end

section
variable {D : Network}

theorem pad_binary (hb : binary D) : binary (padded D) := by
  exact GalledPlanarity.pad_binary hb

end

theorem padded_classes {D : Network} (hd : rooted D) : rooted (padded D) ∧ normal (padded D) ∧
    temporal (padded D) ∧ treeBased (padded D) ∧ (binary D → binary (padded D)) := by
  exact GalledPlanarity.padded_classes hd

end GalledPlanarityChallenge
