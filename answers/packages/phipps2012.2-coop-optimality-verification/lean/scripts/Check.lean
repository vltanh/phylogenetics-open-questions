import CoopVerify.Solution

open CoopVerify Finset
open scoped NNReal BigOperators Classical

example (G : Graph) {t v a b : Vertex} {e : Edge}
    (htv : G.edgesAt t = [e]) (hEnds : e.left = t ∧ e.right = v)
    (ha : a ≠ t) (hb : b ≠ t) {x y z : ℝ≥0}
    (hX : IsDistance G t a x) (hY : IsDistance G t b y) (hZ : IsDistance G a b z) :
    z + 2 * e.length ≤ x + y := by
  exact singleton_bound G htv hEnds ha hb hX hY hZ

example (G : Graph) (f h : ℕ) (_hf : 0 < f)
    (hRank : G.length + 1 = (vertices G).card + f)
    (hDegree : ∀ v ∈ vertices G, degree G v = 1 ∨ 3 ≤ degree G v)
    (hLeaves : ((vertices G).filter (fun v => degree G v = 1)).card ≤ h) :
    (vertices G).card + 2 ≤ 2 * f + 2 * h ∧ G.length + 3 ≤ 3 * f + 2 * h := by
  exact kernel_size_bound G f h hRank hDegree hLeaves

example (G : Graph) (C : BridgeChain G) (a : Vertex)
    (ha : a ∉ C.points)
    (d : Vertex → ℝ≥0) (hd : ∀ v ∈ C.points, IsDistance G a v (d v)) :
    (∀ i j : Fin C.points.length, i < j → d (C.points.get i) < d (C.points.get j)) ∨
    (∀ i j : Fin C.points.length, i < j → d (C.points.get j) < d (C.points.get i)) := by
  exact bridge_order G C a ha d hd

example (G : Graph) (D : Vertex → Vertex → ℝ≥0)
    {s t u v z : Vertex} {p q r k : ℝ≥0}
    (h : Repels D s t u v)
    (hDist : ∀ a b, IsDistance G a b (D a b))
    (h1 : PathWeight G s z p) (h2 : PathWeight G z t q)
    (h3 : PathWeight G u z r) (h4 : PathWeight G z v k)
    (hP : p + q = D s t) (hQ : r + k = D u v) :
    False := by
  exact repelling_paths_disjoint G D h (hDist s u) (hDist t v) (hDist s v) (hDist t u) h1 h2 h3 h4 hP hQ

example :
    reference.length + 1 = (vertices reference).card + 3 ∧
    ∀ i j : Fin 9, IsDistance reference (referenceTaxon i) (referenceTaxon j) (data i j) := by
  exact three_face_upper

example :
    ¬ HasRepellingSelection (cyclePairs (List.range 9)) ∧
    (∀ i j, i ≤ j → j < 18 → (i = j → i % 2 = 1) →
      ¬ HasRepellingSelection (thetaCore i j)) ∧
    (∀ r k, r < 9 → 0 < k → k < 9 → ¬ HasRepellingSelection (figureEight r k false)) ∧
    (∀ r k, r < 9 → 0 < k → k < 8 → ¬ HasRepellingSelection (figureEight r k true)) := by
  exact no_low_face_selection

example : active [(true,false),idle,(false,true)] = [(true,false),(false,true)] := by
  decide +kernel

example : profile [idle] = profile [] := by
  ext s
  rw [prefix_profile]
  simp [idle,allowed]

example : ¬ separates [(1,4)] 9 9 5 := by decide +kernel

example : ¬ distanceCertificate model (modelPotentials 0) 0 1 15 [(1,14)] := by
  decide +kernel
