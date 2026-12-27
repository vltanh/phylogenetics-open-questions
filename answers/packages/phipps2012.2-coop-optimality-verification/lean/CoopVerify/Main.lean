import Mathlib

/-!
# Verifying minimum-face realizations with small plane cores
-/

namespace CoopVerify

open scoped NNReal BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

abbrev Vertex := ℕ

structure Edge where
  left : Vertex
  right : Vertex
  length : ℝ≥0
  deriving DecidableEq

abbrev Graph := List Edge

def Graph.edgesAt (G : Graph) (v : Vertex) : Graph :=
  G.filter fun e => e.left = v ∨ e.right = v

def degree (G : Graph) (v : Vertex) : ℕ :=
  (G.filter fun e => e.left = v).length + (G.filter fun e => e.right = v).length

def vertices (G : Graph) : Finset Vertex :=
  (G.flatMap fun e => [e.left, e.right]).toFinset

def Link (G : Graph) (x y : Vertex) (w : ℝ≥0) : Prop :=
  ∃ e ∈ G, e.length = w ∧
    ((e.left = x ∧ e.right = y) ∨ (e.left = y ∧ e.right = x))

inductive PathWeight (G : Graph) : Vertex → Vertex → ℝ≥0 → Prop
  | nil (v : Vertex) : PathWeight G v v 0
  | cons {x y z : Vertex} {w w' : ℝ≥0} :
      Link G x y w → PathWeight G y z w' → PathWeight G x z (w + w')

def IsDistance (G : Graph) (x y : Vertex) (d : ℝ≥0) : Prop :=
  IsLeast {w | PathWeight G x y w} d

private theorem PathWeight.append {G : Graph} {s t u : Vertex} {p q : ℝ≥0}
    (a : PathWeight G s t p) (b : PathWeight G t u q) : PathWeight G s u (p + q) := by
  induction a with
  | nil => simpa using b
  | cons e _ ih =>
    rw [add_assoc]
    exact .cons e (ih b)

private theorem PathWeight.reverse {G : Graph} {s t : Vertex} {p : ℝ≥0}
    (a : PathWeight G s t p) : PathWeight G t s p := by
  induction a with
  | nil => exact .nil _
  | @cons x y z w w' e _ ih =>
    obtain ⟨edge, hin, heq, horient⟩ := e
    have back : Link G y x w := ⟨edge, hin, heq, horient.symm⟩
    have step : PathWeight G y x w := by
      simpa using (PathWeight.cons back (.nil x))
    rw [add_comm]
    exact ih.append step

private theorem strip_leaf {G : Graph} {t v a : Vertex} {e : Edge} {w : ℝ≥0}
    (htv : G.edgesAt t = [e]) (hEnds : e.left = t ∧ e.right = v)
    (ha : a ≠ t) (h : PathWeight G t a w) :
    ∃ r, w = e.length + r ∧ PathWeight G v a r := by
  cases h with
  | nil => exact (ha rfl).elim
  | @cons _ u _ r q hstep htail =>
    obtain ⟨f, hmem, hlen, horient⟩ := hstep
    have hft : f.left = t ∨ f.right = t := by tauto
    have hf : f ∈ G.edgesAt t := List.mem_filter.mpr ⟨hmem, decide_eq_true hft⟩
    rw [htv, List.mem_singleton] at hf
    subst f
    have huv : u = v := by rcases horient with h'|h' <;> grind
    subst u
    exact ⟨q, by rw [hlen], htail⟩

/-- Lemma 1, an outer terminal leaf uses at most the neighboring singleton coefficient. -/
theorem singleton_bound (G : Graph) {t v a b : Vertex} {e : Edge}
    (htv : G.edgesAt t = [e]) (hEnds : e.left = t ∧ e.right = v)
    (ha : a ≠ t) (hb : b ≠ t) {x y z : ℝ≥0}
    (hX : IsDistance G t a x) (hY : IsDistance G t b y) (hZ : IsDistance G a b z) :
    z + 2 * e.length ≤ x + y := by
  obtain ⟨r, hr, h₁⟩ := strip_leaf htv hEnds ha hX.1
  obtain ⟨s, hs, h₂⟩ := strip_leaf htv hEnds hb hY.1
  have h : z ≤ r + s := hZ.2 (h₁.reverse.append h₂)
  rw [hr, hs, two_mul]
  exact (add_le_add_left h _).trans_eq (by ac_rfl)

/-- Lemma 1, the pre-suppression leaf count bounds the core via degree excess. -/
theorem kernel_size_bound (G : Graph) (f h : ℕ)
    (hRank : G.length + 1 = (vertices G).card + f)
    (hDegree : ∀ v ∈ vertices G, degree G v = 1 ∨ 3 ≤ degree G v)
    (hLeaves : ((vertices G).filter (fun v => degree G v = 1)).card ≤ h) :
    (vertices G).card + 2 ≤ 2 * f + 2 * h ∧ G.length + 3 ≤ 3 * f + 2 * h := by
  have sumDegrees : ∀ (E : Graph), E ⊆ G → (∑ v ∈ vertices G, degree E v) = 2 * E.length := by
    intro E
    induction E with
    | nil => simp [degree]
    | cons e E ih =>
      intro sub
      have he : e ∈ G := sub (by simp)
      have hl : e.left ∈ vertices G := by
        exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
      have hr : e.right ∈ vertices G := by
        exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
      have h : ∀ v, degree (e :: E) v = degree E v +
          (if e.left = v then 1 else 0) + (if e.right = v then 1 else 0) := by
        intro v
        simp [degree, List.filter_cons]
        split_ifs <;> simp <;> omega
      simp_rw [h]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ih (fun x hx => sub (by simp [hx]))]
      simp [hl, hr]
      omega
  have h : ∑ _v ∈ vertices G, 3 ≤
      ∑ v ∈ vertices G, (degree G v + if degree G v = 1 then 2 else 0) := by
    apply Finset.sum_le_sum
    intro v hv
    rcases hDegree v hv with h1|h3
    · simp [h1]
    · split <;> omega
  rw [Finset.sum_add_distrib, sumDegrees G (fun _ hx => hx), ← Finset.sum_filter] at h
  simp only [Finset.sum_const, smul_eq_mul] at h
  omega

def Connected (G : Graph) (x y : Vertex) : Prop := ∃ w, PathWeight G x y w

def IsBridge (G : Graph) (e : Edge) : Prop :=
  e ∈ G ∧ ¬ Connected (G.filter (· ≠ e)) e.left e.right

/-- A sequence from one endpoint of a bridge path to the other. -/
structure BridgeChain (G : Graph) where
  points : List Vertex
  distinct : points.Nodup
  size : 2 ≤ points.length
  steps : ∀ i : ℕ, ∀ (hi : i + 1 < points.length),
    ∃ e ∈ G, IsBridge G e ∧ 0 < e.length ∧
      let u := points.get ⟨i, by omega⟩
      let v := points.get ⟨i + 1, hi⟩
      (e.left = u ∧ e.right = v) ∨ (e.left = v ∧ e.right = u)
  degreeTwo : ∀ i : ℕ, ∀ (hi : i + 1 < points.length),
    0 < i → degree G (points.get ⟨i, by omega⟩) = 2

/-- Lemma 2, distance sorting recovers the placement order up to reversal. -/
theorem bridge_order (G : Graph) (C : BridgeChain G) (a : Vertex)
    (ha : a ∉ C.points)
    (d : Vertex → ℝ≥0) (hd : ∀ v ∈ C.points, IsDistance G a v (d v)) :
    (∀ i j : Fin C.points.length, i < j → d (C.points.get i) < d (C.points.get j)) ∨
    (∀ i j : Fin C.points.length, i < j → d (C.points.get j) < d (C.points.get i)) := by
  sorry

def Repels {α : Type} (D : α → α → ℝ≥0) (s t u v : α) : Prop :=
  D s t + D u v < max (D s u + D t v) (D s v + D t u)

/-- The repelling constraint follows by switching at a shared vertex. -/
theorem repelling_paths_disjoint (G : Graph) (D : Vertex → Vertex → ℝ≥0)
    {s t u v z : Vertex} {p q r k : ℝ≥0}
    (h : Repels D s t u v)
    (hsu : IsDistance G s u (D s u)) (htv : IsDistance G t v (D t v))
    (hsv : IsDistance G s v (D s v)) (htu : IsDistance G t u (D t u))
    (h1 : PathWeight G s z p) (h2 : PathWeight G z t q)
    (h3 : PathWeight G u z r) (h4 : PathWeight G z v k)
    (hP : p + q = D s t) (hQ : r + k = D u v) :
    False := by
  apply (not_le_of_gt h)
  rw [← hP, ← hQ]
  apply max_le
  · have hsu' : D s u ≤ p + r := hsu.2 (h1.append h3.reverse)
    have htv' : D t v ≤ q + k := htv.2 (h2.reverse.append h4)
    exact (add_le_add hsu' htv').trans_eq (by ac_rfl)
  · have hsv' : D s v ≤ p + k := hsv.2 (h1.append h4)
    have htu' : D t u ≤ q + r := htu.2 (h2.reverse.append h3.reverse)
    exact (add_le_add hsv' htu').trans_eq (by ac_rfl)

def data : Fin 9 → Fin 9 → ℕ :=
  ![![0,14,32,44,44,38,30,24,6],
    ![14,0,18,30,30,24,22,16,20],
    ![32,18,0,12,34,30,40,34,38],
    ![44,30,12,0,22,28,50,46,50],
    ![44,30,34,22,0,6,28,34,50],
    ![38,24,30,28,6,0,22,28,44],
    ![30,22,40,50,28,22,0,6,24],
    ![24,16,34,46,34,28,6,0,18],
    ![6,20,38,50,50,44,24,18,0]]

def referenceTaxon : Fin 9 → Vertex := ![0, 1, 3, 4, 5, 6, 7, 8, 9]

def cyclePairs (word : List Vertex) : List (Vertex × Vertex) :=
  word.zip (word.tail ++ word.take 1)

def reference : Graph :=
  ((cyclePairs (List.range 10)).zip
      ([14, 6, 12, 12, 22, 6, 22, 6, 18, 6] : List ℝ≥0)).map
      (fun ((x, y), w) => ⟨x, y, w⟩) ++ [⟨1, 8, 16⟩, ⟨2, 6, 18⟩]

/-- The comparison graph has the target distances and Euler face count three. -/
theorem three_face_upper :
    reference.length + 1 = (vertices reference).card + 3 ∧
    ∀ i j : Fin 9, IsDistance reference (referenceTaxon i) (referenceTaxon j) (data i j) := by
  sorry

abbrev Unweighted := List (Vertex × Vertex)

def OnEdges (G : Unweighted) (path : List Vertex) : Prop :=
  ∀ edge ∈ List.zip path path.tail, edge ∈ G ∨ (edge.2, edge.1) ∈ G

def ValidPath (G : Unweighted) (path : List Vertex) (u v : Vertex) : Prop :=
  path.Nodup ∧ path.head? = some u ∧ path.getLast? = some v ∧ OnEdges G path

def disjointPaths (p q : List Vertex) : Prop := Disjoint p.toFinset q.toFinset

def HasRepellingSelection (G : Unweighted) : Prop :=
  ∃ paths : Fin 9 → Fin 9 → List Vertex,
    (∀ i j, ValidPath G (paths i j) i.val j.val) ∧
    ∀ s t u v,
      Repels (fun i j => (data i j : ℝ≥0)) s t u v →
      disjointPaths (paths s t) (paths u v)

def endpoint (slot fallback : ℕ) : ℕ :=
  if slot % 2 = 0 then slot / 2 else fallback

/-- The exterior cycle with the two possible added attachment vertices. -/
def thetaCore (i j : ℕ) : Unweighted :=
  let a := endpoint i 9
  let b := endpoint j 10
  let word := (List.range 9).flatMap fun x =>
    [x] ++ (if i = 2 * x + 1 then [a] else []) ++ (if j = 2 * x + 1 then [b] else [])
  cyclePairs word ++ [(a, b)]

def rotated (r : ℕ) : List Vertex := (List.range 9).map fun k => (r + k) % 9

def figureEight (r k : ℕ) (labeled : Bool) : Unweighted :=
  let word := rotated r
  if labeled then
    cyclePairs (word.take (k + 1)) ++ cyclePairs (r % 9 :: word.drop (k + 1))
  else
    cyclePairs (9 :: word.take k) ++ cyclePairs (9 :: word.drop k)

/-- The finite certificate rules out the cycle, theta, and figure-eight placements. -/
theorem no_low_face_selection :
    ¬ HasRepellingSelection (cyclePairs (List.range 9)) ∧
    (∀ i j, i ≤ j → j < 18 → (i = j → i % 2 = 1) →
      ¬ HasRepellingSelection (thetaCore i j)) ∧
    (∀ r k, r < 9 → 0 < k → k < 9 → ¬ HasRepellingSelection (figureEight r k false)) ∧
    (∀ r k, r < 9 → 0 < k → k < 8 → ¬ HasRepellingSelection (figureEight r k true)) := by
  sorry

end

end CoopVerify
