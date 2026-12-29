module
public import LocalParameterBox.Results
public section
noncomputable section

namespace LocalParameterBoxChallenge
open LocalParameterBox

theorem perturb_value (s : Plane) (m p : V) (t : ℝ) :
    val s (pert m p t) = val s p + t * dot s.slope (m-p) +
      s.slope 0*t^2 + s.slope 1*t^3 + s.slope 2*t^4 := by
  exact LocalParameterBox.perturb_value s m p t

theorem oracle_robust (D A : Finset Plane) (m p : V) (hmi : m ∈ interior (domain D))
    (hp : p ∈ domain D) (s : Plane) (hw : wins m p A s) :
    optimal A s p ∧ robust (domain D) A s := by
  exact LocalParameterBox.oracle_robust D A m p hmi hp s hw

theorem grid_oracle (d : α → α → ℝ) (x y : List α) (m p : V) (T : Plane → Plane)
    (hzero : T zero = zero) (hadd : ∀ s t, T (plus s t) = plus (T s) (T t)) :
    ∃ s, oracle d x y m p T = some s ∧ wins m p (scores d x y T) s := by
  exact LocalParameterBox.grid_oracle d x y m p T hzero hadd

theorem vertices_span (D S : Finset Plane) (s : Plane) (compact : IsCompact (domain D)) :
    convexHull ℝ {p | extreme (cell (domain D) S s) p} = cell (domain D) S s := by
  exact LocalParameterBox.vertices_span D S s compact

theorem vertex_certificate (D A S : Finset Plane) (compact : IsCompact (domain D))
    (hs : S ⊆ A) (hne : S.Nonempty)
    (certificate : ∀ p, cellVertex (domain D) S p → agrees A S p) :
    ∀ p ∈ domain D, agrees A S p := by
  exact LocalParameterBox.vertex_certificate D A S compact hs hne certificate

theorem extreme_subset {X : Type} [AddCommGroup X] [Module ℝ X] (K L : Set X)
    (p : X) (hl : L ⊆ K) (hp : p ∈ L) (h : extreme K p) : extreme L p := by
  exact LocalParameterBox.extreme_subset K L p hl hp h

theorem success_vertex (B : Set V) (A S : Finset Plane) (p : V)
    (hs : S ⊆ A) (hv : cellVertex B S p) (ha : agrees A S p) :
    p ∈ graphVertices B A := by
  exact LocalParameterBox.success_vertex B A S p hs hv ha

theorem run_charges (B : Set V) (m : V) (A S : Finset Plane) (C : Finset V) (n : Nat)
    (h : Run B m A S C n) : n = S.card + C.card := by
  exact LocalParameterBox.run_charges B m A S C n h

theorem run_invariant (D A S : Finset Plane) (m : V) (C : Finset V) (n : Nat)
    (hmi : m ∈ interior (domain D)) (h : Run (domain D) m A S C n) :
    (∀ s ∈ S, robust (domain D) A s) ∧
    (∀ p ∈ C, p ∈ graphVertices (domain D) A ∧ agrees A S p) := by
  exact LocalParameterBox.run_invariant D A S m C n hmi h

theorem finite_graph (D A : Finset Plane) (compact : IsCompact (domain D)) :
    (graphVertices (domain D) A).Finite := by
  exact LocalParameterBox.finite_graph D A compact

theorem query_bound (D A S : Finset Plane) (m : V) (C : Finset V) (n : Nat)
    (hmi : m ∈ interior (domain D)) (hcomp : IsCompact (domain D))
    (h : Run (domain D) m A S C n) :
    n ≤ ({s : Plane | robust (domain D) A s} : Set Plane).ncard +
      (graphVertices (domain D) A).ncard := by
  exact LocalParameterBox.query_bound D A S m C n hmi hcomp h

theorem output (D A S : Finset Plane) (m : V) (C : Finset V) (n : Nat)
    (hmi : m ∈ interior (domain D)) (hcomp : IsCompact (domain D))
    (h : Run (domain D) m A S C n) (stop : done (domain D) S C) :
    (∀ p ∈ domain D, agrees A S p) ∧ (∀ s, s ∈ S ↔ robust (domain D) A s) := by
  exact LocalParameterBox.output D A S m C n hmi hcomp h stop

theorem progress (D A S : Finset Plane) (m : V) (C : Finset V) (n : Nat)
    (hmi : m ∈ interior (domain D)) (h : Run (domain D) m A S C n)
    (unfinished : ¬ done (domain D) S C) :
    ∃ S' C', Run (domain D) m A S' C' (n+1) := by
  exact LocalParameterBox.progress D A S m C n hmi h unfinished

theorem bary_relative (Q : Finset V) (h : Q.Nonempty) :
    relativePoint (convexHull ℝ (Q : Set V)) (bary Q) := by
  exact LocalParameterBox.bary_relative Q h

theorem face_ties (A : Finset Plane) (s : Plane) (G : Set V) (p q : V)
    (hs : ∀ z ∈ G, optimal A s z) (hp : relativePoint G p) (hq : relativePoint G q) :
    ∀ f ∈ A, optimal A f p ↔ optimal A f q := by
  exact LocalParameterBox.face_ties A s G p q hs hp hq

theorem path_face_ties (d : α → α → ℝ) (x y : List α) (T : Plane → Plane)
    (s : Plane) (G : Set V) (p q : V) (path : Path) (hpath : path ∈ paths x.length y.length)
    (hs : ∀ z ∈ G, optimal (scores d x y T) s z)
    (hp : relativePoint G p) (hq : relativePoint G q) :
    optimal (scores d x y T) (T (summary d x y path)) p ↔
    optimal (scores d x y T) (T (summary d x y path)) q := by
  exact LocalParameterBox.path_face_ties d x y T s G p q path hpath hs hp hq

theorem chart_identity (s : Plane) (σ q : V) (hq : ∀ i, 0 ≤ q i) :
    chart q ∈ simplex ∧ 0 < mass (chart q) ∧
    val (change σ s) (chart q) = mass (chart q) * val s (signed σ q) := by
  exact LocalParameterBox.chart_identity s σ q hq

theorem chart_inverse (z : V) (hz : z ∈ simplex) (ht : 0 < mass z) :
    (∀ i, 0 ≤ z i / mass z) ∧ chart (fun i => z i / mass z) = z := by
  exact LocalParameterBox.chart_inverse z hz ht

theorem chart_ties (A : Finset Plane) (σ q : V) (hq : ∀ i, 0 ≤ q i) (s : Plane)
    (hs : s ∈ A) : optimal A s (signed σ q) ↔
      optimal (A.image (change σ)) (change σ s) (chart q) := by
  exact LocalParameterBox.chart_ties A σ q hq s hs

end LocalParameterBoxChallenge
