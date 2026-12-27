module

public import CoopVerify.Statements
public import CoopVerify.Gate
public import CoopVerify.Hubs
public import CoopVerify.HubData
public import CoopVerify.Splits
public import CoopVerify.Search
public import CoopVerify.Optimal
public import CoopVerify.Ladder
public import CoopVerify.Core
public import CoopVerify.Compression

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

namespace Proof

/-- `lem:core` -/
theorem singleton_bound (G : Graph) {t v a b : Vertex} {e : Edge}
    (htv : G.edgesAt t = [e]) (hEnds : e.left = t ∧ e.right = v)
    (ha : a ≠ t) (hb : b ≠ t) {x y z : ℝ≥0}
    (hX : IsDistance G t a x) (hY : IsDistance G t b y) (hZ : IsDistance G a b z) :
    z + 2 * e.length ≤ x + y := by
  exact pendant G htv hEnds ha hb hX hY hZ

/-- `lem:core` -/
theorem kernel_size_bound (G : Graph) (f h : ℕ)
    (hRank : G.length + 1 = (vertices G).card + f)
    (hDegree : ∀ v ∈ vertices G, degree G v = 1 ∨ 3 ≤ degree G v)
    (hLeaves : ((vertices G).filter (fun v => degree G v = 1)).card ≤ h) :
    (vertices G).card + 2 ≤ 2 * f + 2 * h ∧ G.length + 3 ≤ 3 * f + 2 * h := by
  exact kernel G f h hRank hDegree hLeaves

/-- `lem:bridge` -/
theorem bridge_order (G : Graph) (C : BridgeChain G) (a : Vertex)
    (ha : a ∉ C.points)
    (d : Vertex → ℝ≥0) (hd : ∀ v ∈ C.points, IsDistance G a v (d v)) :
    (∀ i j : Fin C.points.length, i < j → d (C.points.get i) < d (C.points.get j)) ∨
    (∀ i j : Fin C.points.length, i < j → d (C.points.get j) < d (C.points.get i)) := by
  exact sorted G C a ha d hd

/-- `thm:fan` -/
theorem repelling_paths_disjoint (G : Graph) (D : Vertex → Vertex → ℝ≥0)
    {s t u v z : Vertex} {p q r k : ℝ≥0}
    (h : Repels D s t u v)
    (hsu : IsDistance G s u (D s u)) (htv : IsDistance G t v (D t v))
    (hsv : IsDistance G s v (D s v)) (htu : IsDistance G t u (D t u))
    (h1 : PathWeight G s z p) (h2 : PathWeight G z t q)
    (h3 : PathWeight G u z r) (h4 : PathWeight G z v k)
    (hP : p + q = D s t) (hQ : r + k = D u v) :
    False := by
  exact repelling G D h hsu htv hsv htu h1 h2 h3 h4 hP hQ

/-- `thm:example` -/
theorem three_face_upper :
    reference.length + 1 = (vertices reference).card + 3 ∧
    ∀ i j : Fin 9, IsDistance reference (referenceTaxon i) (referenceTaxon j) (data i j) := by
  exact ⟨upper_check, realizes_data⟩

/-- `prop:selection` -/
theorem no_low_face_selection :
    ¬ HasRepellingSelection (cyclePairs (List.range 9)) ∧
    (∀ i j, i ≤ j → j < 18 → (i = j → i % 2 = 1) →
      ¬ HasRepellingSelection (thetaCore i j)) ∧
    (∀ r k, r < 9 → 0 < k → k < 9 → ¬ HasRepellingSelection (figureEight r k false)) ∧
    (∀ r k, r < 9 → 0 < k → k < 8 → ¬ HasRepellingSelection (figureEight r k true)) := by
  refine ⟨obstruction cycleCut,?_,?_,?_⟩
  · intro i j hij hj _
    exact obstruction (checkTheta ⟨i, by omega⟩ ⟨j,hj⟩)
  · intro r k hr _ hk
    exact obstruction (checkEight ⟨r,hr⟩ ⟨k,hk⟩).1
  intro r k hr _ hk
  exact obstruction (checkEight ⟨r,hr⟩ ⟨k,by omega⟩).2

/-- `thm:fan` -/
theorem fan_inequality {α : Type} {k : ℕ} (D : α → α → ℝ≥0) (G : Graph)
    (f : α → Vertex) (h : Fits G f D) (g : OneComponent G)
    (W : FanWitness D k) (pos : 0 < k) : (vertices G).card + k ≤ G.length + 2 := by
  exact fan_count h g W pos

/-- `thm:example` -/
theorem three_face_minimum :
    (∀ i j, data i j = splitMetric i j) ∧
    (OneComponent reference ∧ Fits reference referenceTaxon metric ∧
      reference.length + 1 = (vertices reference).card + 3) ∧
    ∀ G : Graph, ∀ f : Fin 9 → Vertex, OneComponent G →
      (∀ i j, IsDistance G (f i) (f j) (data i j)) →
      (vertices G).card + 3 ≤ G.length + 1 := by
  exact ⟨split_check,⟨connected_reference,fits_reference,upper_check⟩,data_lower⟩

/-- `thm:example` -/
theorem fixed_route_certificate {G : IntegralGraph} {p : List ℕ} {x y w : ℕ}
    {route : List (ℕ × ℕ)} (h : distanceCertificate G p x y w route) :
    IsDistance (realize G) x y w := by
  exact distance_certificate_sound h

/-- `lem:weights` -/
theorem singleton_identity {α β : Type} [Fintype β] (s : β → α → Bool) (w : β → ℝ≥0)
    (x a b : α) :
    splitSum s w x a + splitSum s w x b = splitSum s w a b +
      2 * (∑ i, if Isolates (s i) x a b then w i else 0) := by
  exact isolates_formula s w x a b

/-- `lem:weights` -/
theorem circular_difference {α β : Type} [Fintype β] (s : β → α → Bool) (w : β → ℝ≥0)
    (x y u v : α) (h : ∀ i, NotAlternating (s i) x y u v) :
    splitSum s w x u + splitSum s w y v = splitSum s w x v + splitSum s w y u +
      2 * (∑ i, if contribution (s i) x y u v then w i else 0) := by
  exact chord_formula s w x y u v h

/-- `lem:flow` -/
theorem parity_cut_bound {α β ι : Type} [Fintype β] [Fintype ι] (s : β → α → Bool)
    (w : β → ℝ≥0) (a b : ι → α) (cross : β → Bool)
    (switches : ∀ d, cross d → Odd ((∑ i, (s d (a i)).toNat) + ∑ i, (s d (b i)).toNat)) :
    (∑ d, if cross d then w d else 0) ≤ ∑ i, splitSum s w (a i) (b i) := by
  exact cut_charge s w a b cross (fun d k => split_separates (s d) a b (switches d k))

/-- `thm:route` -/
theorem reweight_by_support {V E D I P : Type}
    [Fintype E] [DecidableEq E] [Fintype D] [Fintype P]
    (H : Supply V E) (T : Requests V D I) (w : D → ℝ≥0) (L : E → ℝ≥0)
    (m : D → P → ℝ≥0) (r : D → P → List E)
    (pos : ∀ d, 0 < w d) (full : ∀ d, ∑ p, m d p = w d)
    (admissible : ∀ e, load m r e ≤ L e)
    (routes : ∀ d p, 0 < m d p → Journey H (T.src d) (r d p) (T.dst d))
    (exactly : RealizesCuts H T w L) :
    ∃ pick : D → P, (∀ d, 0 < m d (pick d)) ∧
      Tight H T (fun d => r d (pick d)) ∧
      ∀ w', RealizesCuts H T w' (cost w' (fun d => r d (pick d))) := by
  obtain ⟨pick,s⟩ := mass_choice pos full
  have t := thin full admissible routes exactly pick s
  exact ⟨pick,s,t,t.evaluates⟩

/-- `thm:route` -/
theorem integral_loads {D E : Type} [Fintype D] [DecidableEq E]
    (w : D → ℕ) (r : D → List E) (e : E) :
    cost (fun d => (w d : ℝ≥0)) r e = ((∑ d, w d * List.count e (r d) : ℕ) : ℝ≥0) := by
  exact integral_cost w r e

/-- `lem:sum` -/
theorem shared_geodesic_vertex {α : Type} {G : Graph} {f : α → Vertex} {D : α → α → ℝ≥0}
    {x a b c d : α} {z : Vertex} {A B : Set α}
    (h : Fits G f D) (g : Positive G) (u : Across D x A B)
    (p : SideRoute D x A a b) (q : SideRoute D x B c d)
    (r : Via G (f a) (f b) (D a b) z) (s : Via G (f c) (f d) (D c d) z) :
    z = f x := by
  exact overlap h g u p q r s

/-- `lem:sum` -/
theorem rank_gluing (G : Graph) (X Y : Finset Vertex) (R T : Finset Edge)
    (g : OneComponent G) (sub : X ∪ Y ⊆ vertices G) (one : (X ∩ Y).card = 1)
    (p : R ⊆ internal G X) (q : T ⊆ internal G Y) (d : Disjoint R T) :
    R.card + T.card + (vertices G).card + 1 ≤ G.length + X.card + Y.card := by
  exact rank_union G X Y R T g sub one p q d

/-- `lem:prices` -/
theorem bounded_core_prices {V E D I : Type} [Fintype I]
    (H : Supply V E) (Q : CoreQuery V D I) :
    (∃ r, Q.ok H r) ↔
      Q.available H ∧ ∃ w : E → ℕ, (∀ e, w e ≤ Fintype.card I) ∧
       ∀ pick : V → V → List E,
        (∀ x y, (∃ p, Journey H x p y) → Best H w x y (pick x y)) →
        Q.ok H (fun d => pick (Q.first d) (Q.last d)) := by
  exact price_test

/-- `lem:runs` -/
theorem route_collision {V E D I : Type} {Q : CoreQuery V D I} {H : Supply V E}
    {r : D → List E} (h : Q.ok H r) (a b : D) (i : I)
    (x : Q.first a = Q.first b) (p : Q.left i a = Q.right i a)
    (q : Q.left i b = Q.right i b) : Q.left i a = Q.left i b := by
  exact collision h a b i x p q

/-- `lem:runs` -/
theorem aligned_ladders {n b : ℕ} (R : Runs n b) :
    (univ.image R.key).card ≤ b * (b * 2) ∧
    (∀ i j k, i < j → j < k → R.key i = R.key k → R.key i = R.key j) ∧
    (∀ i j, i < j → R.key i = R.key j → R.mate i < R.mate j) ∧
    ∀ a, (R.block a).image R.mate = R.block (opposite a) := by
  exact ⟨R.width,fun _ _ _ => R.convex,fun _ _ => R.mates,R.image⟩

/-- `lem:profiles` -/
theorem event_limit {masks es : List Bits} (h : es ∈ profile masks) : es.length ≤ 2 := by
  obtain ⟨y,_,l,rfl⟩ := h
  exact (active_length y).trans l

/-- `lem:profiles` -/
theorem prefix_profile (a : Bits) (l es : List Bits) :
    es ∈ profile (a :: l) ↔ es ∈ profile l ∨
     ∃ e ys, allowed a e ∧ e ≠ idle ∧ ys ∈ profile l ∧ effort (e :: ys) ≤ 2 ∧ e :: ys = es := by
  exact profile_step a l es

/-- `lem:profiles` -/
theorem panel_equivalence {M : Type} (w w' : M → List Bits)
    (eq : ∀ j, profile (w j) = profile (w' j))
    (join extend : (M → Reading) → Prop) :
    Panel w join extend ↔ Panel w' join extend := by
  exact ⟨transfer eq join extend,transfer (fun j => (eq j).symm) join extend⟩

/-- `thm:search` -/
theorem compressed_search {M V E I : Type} [Fintype I] (Q : Layout V M)
    (H : Supply V E) (w v : M → List Bits) (code : I → M → Reading)
    (eq : ∀ j, profile (w j) = profile (v j)) (h : Sample v Q.join code) :
    (∃ r, Q.fits w H r) ↔
      (∀ j, ∃ p, Journey H (Q.first j) p (Q.last j)) ∧
      ∃ weight : E → ℕ, (∀ e, weight e ≤ Fintype.card I) ∧
        ∀ pick : V → V → List E,
          (∀ x y, (∃ p, Journey H x p y) → Best H weight x y (pick x y)) →
          Q.fits v H (fun j => pick (Q.first j) (Q.last j)) := by
  exact solve eq h

/-- `lem:paint` -/
theorem event_painting (S : Set Chord) (k : ℕ) : Paint S k ↔ Covers S k := by
  exact paint_cover

/-- `lem:paint` -/
theorem bounded_face_coloring {V E : Type} {H : Supply V E} {S : Set Chord} {k : ℕ}
    (r : DiskRoutes H S k) : Paint S k := by
  exact paint_of_routes r

/-- `thm:hubs` -/
theorem maximal_incident_cliques {S : Set Chord} (h : S.Finite) (color : Paint S 2) :
    ∃ A B, A ⊆ S ∧ B ⊆ S ∧ Gates A B ∧
      ∀ x ∈ S, ∀ y ∈ S, Interlace x y → x ∈ A ∧ y ∈ A ∨ x ∈ B ∧ y ∈ B := by
  exact saturate_two h color

/-- `lem:gate` -/
theorem exclusive_chord {A B : Set Chord} {x : Chord} (h : Gates A B)
    (p : x ∈ A \ B) : ∃ y ∈ B \ A, ¬ Meet x y := by
  exact distinct_pair h p

/-- `lem:gate` -/
theorem sector_threshold {A B : Set Chord} {x y : Chord}
    (h : Gates A B) (xA : x ∈ A \ B) (yB : y ∈ B \ A) (order : x.hi < y.lo) :
    ∃ cut : ℕ, x.hi ≤ cut ∧ cut ≤ y.lo ∧
      (∀ p ∈ A \ B, ∀ r, (r = p.lo ∨ r = p.hi) → r ≤ y.lo → r ≤ cut) ∧
      (∀ q ∈ B \ A, ∀ l, (l = q.lo ∨ l = q.hi) → x.hi ≤ l → cut ≤ l) := by
  exact corridor_cut h xA yB order

/-- `thm:hubs` -/
theorem two_hub_extension {n s : ℕ} {c : ℕ → Bool} {L R Z : Set Chord}
    (arc : ArcBits n c) (h : StarPlan n s L R Z) : ∃ a b, StarCheck c L R Z a b := by
  exact extension arc h

/-- `thm:example` -/
theorem odd_cycle_obstruction : ¬ Paint (NineSupport splitGaps) 2 := by
  exact triangle

end Proof

end
end CoopVerify
