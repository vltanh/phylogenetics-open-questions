import TwoSiteVertices.Main

/-! Independent Palomar solution; source-reviewed draft, uncompiled. -/

namespace TwoSiteVerticesChallenge

-- BEGIN SHARED DEFINITIONS
abbrev Point (I : Type*) := ℝ × (I → ℝ)

def lower (L p t : ℝ) : ℝ := max 0 (t - L + p)
def upper (p t : ℝ) : ℝ := min t p

/-- The reduced, gauge-fixed two-site metric interval. -/
def intervalPolytope {I : Type*} (p : I → ℝ) (L : ℝ) : Set (Point I) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ L ∧
    ∀ i, lower L (p i) z.1 ≤ z.2 i ∧ z.2 i ≤ upper (p i) z.1}

def interiorLevels {I : Type*} (p : I → ℝ) (L : ℝ) : Prop :=
  ∀ i, 0 < p i ∧ p i < L

def corner {I : Type*} (p : I → ℝ) (L t : ℝ) (s : I → Bool) : Point I :=
  (t, fun i => if s i then upper (p i) t else lower L (p i) t)

def lowerTip {I : Type*} : Point I := (0, fun _ => 0)
def upperTip {I : Type*} (p : I → ℝ) (L : ℝ) : Point I := (L, p)

/-- A selected upper endpoint bends at `p i`; a selected lower endpoint
bends at `L - p i`. -/
def hingeTime {I : Type*} (p : I → ℝ) (L : ℝ) (i : I) (s : I → Bool) : ℝ :=
  if s i then p i else L - p i

def hingeVertex {I : Type*} (p : I → ℝ) (L : ℝ) (q : I × (I → Bool)) : Point I :=
  corner p L (hingeTime p L q.1 q.2) q.2

noncomputable def vertexList {I : Type*} [Fintype I] (p : I → ℝ) (L : ℝ) :
    Finset (Point I) := by
  classical
  exact insert lowerTip (insert (upperTip p L) (Finset.univ.image (hingeVertex p L)))

/-- This condition concerns distinct middle coordinates. A single midpoint
level is allowed. -/
def separatedLevels {I : Type*} (p : I → ℝ) (L : ℝ) : Prop :=
  ∀ i j, i ≠ j → p i ≠ p j ∧ p i + p j ≠ L

/-- The symmetric tropical distance, written as a maximum of all ordered
coordinate differences. This equals `max (u-v) - min (u-v)`. -/
noncomputable def tropicalDistance {E : Type*} [Fintype E] [Nonempty E]
    (u v : E → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun q : E × E => (u q.1 - v q.1) - (u q.2 - v q.2))

def twoSiteFW {E : Type*} [Fintype E] [Nonempty E]
    (u v x : E → ℝ) : Prop :=
  ∀ y, tropicalDistance x u + tropicalDistance x v ≤
    tropicalDistance y u + tropicalDistance y v

def pairedFW {E J : Type*} [Fintype E] [Nonempty E] [Fintype J]
    (U V : J → E → ℝ) (x : E → ℝ) : Prop :=
  ∀ y, (∑ j, (tropicalDistance x (U j) + tropicalDistance x (V j))) ≤
    ∑ j, (tropicalDistance y (U j) + tropicalDistance y (V j))

def ProjectivelyEqual {E : Type*} (u v : E → ℝ) : Prop :=
  ∃ c : ℝ, ∀ i, u i = v i + c

/-- Unordered taxon pairs, stored in increasing order. -/
abbrev Edge (n : ℕ) := {q : Fin n × Fin n // q.1 < q.2}

def firstEdge (n : ℕ) (hn : 3 ≤ n) : Edge n :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; decide⟩

def lastEdge (n : ℕ) (hn : 3 ≤ n) : Edge n :=
  ⟨(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩), by change n - 2 < n - 1; omega⟩

def heightScale (n : ℕ) : ℕ := 4 * 5 ^ n

def forwardTree (n : ℕ) (e : Edge n) : ℝ := (5 ^ e.1.2.val : ℕ)

def reverseTree (n : ℕ) (e : Edge n) : ℝ :=
  (heightScale n * 5 ^ (n - 1 - e.1.1.val) : ℕ)

def treeDifference (n : ℕ) (e : Edge n) : ℝ := reverseTree n e - forwardTree n e

def treeWidth (n : ℕ) (hn : 3 ≤ n) : ℝ :=
  treeDifference n (firstEdge n hn) - treeDifference n (lastEdge n hn)

abbrev MiddleEdge (n : ℕ) (hn : 3 ≤ n) :=
  {e : Edge n // e ≠ lastEdge n hn ∧ e ≠ firstEdge n hn}

def treeLevels (n : ℕ) (hn : 3 ≤ n) (e : MiddleEdge n hn) : ℝ :=
  treeDifference n e.1 - treeDifference n (lastEdge n hn)

/-- Every ordered taxon triple satisfies the usual ultrametric inequalities. -/
def IsUltrametric (n : ℕ) (u : Edge n → ℝ) : Prop :=
  ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
    let a := u ⟨(i,j), hij⟩
    let b := u ⟨(i,k), lt_trans hij hjk⟩
    let c := u ⟨(j,k), hjk⟩
    a ≤ max b c ∧ b ≤ max a c ∧ c ≤ max a b

/-- Strict positive heights on all nested clusters give a fully resolved
forward caterpillar, with no zero internal lengths. -/
def IsForwardCaterpillar (n : ℕ) (u : Edge n → ℝ) : Prop :=
  (∀ e, 0 < u e) ∧
  ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
    u ⟨(i,j), hij⟩ < u ⟨(i,k), lt_trans hij hjk⟩ ∧
    u ⟨(i,k), lt_trans hij hjk⟩ = u ⟨(j,k), hjk⟩

def IsReverseCaterpillar (n : ℕ) (u : Edge n → ℝ) : Prop :=
  (∀ e, 0 < u e) ∧
  ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
    u ⟨(j,k), hjk⟩ < u ⟨(i,j), hij⟩ ∧
    u ⟨(i,j), hij⟩ = u ⟨(i,k), lt_trans hij hjk⟩
-- END SHARED DEFINITIONS

/- Theorem 1, exact coordinate normal form -/
theorem normal_form {E : Type*} [Fintype E] [Nonempty E]
    (p x : E → ℝ) (a b : E) (L : ℝ)
    (ha : p a = 0) (hb : p b = L)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ L) (hx : x a = 0) :
    twoSiteFW (fun _ => 0) p x ↔
      0 ≤ x b ∧ x b ≤ L ∧
        ∀ i, lower L (p i) (x b) ≤ x i ∧ x i ≤ upper (p i) (x b) := by
  exact TwoSiteVertices.two_site_box_iff p x a b L ha hb hp hx

/- Theorem 2, complete ordinary vertex list -/
theorem all_ordinary_vertices {I : Type*} [Fintype I] (p : I → ℝ) (L : ℝ)
    (hL : 0 < L) (hp : interiorLevels p L) (z : Point I) :
    z ∈ (intervalPolytope p L).extremePoints ℝ ↔ z ∈ vertexList p L := by
  exact TwoSiteVertices.extreme_iff_list hL hp z

/- Theorem 2, sharp upper bound -/
theorem sharp_upper_bound {I : Type*} [Fintype I] (p : I → ℝ) (L : ℝ)
    (hL : 0 < L) (hp : interiorLevels p L) :
    (vertexList p L).card ≤ Fintype.card I * 2 ^ Fintype.card I + 2 := by
  exact TwoSiteVertices.vertex_count_bound hL hp

/- Theorem 2, necessary and sufficient equality condition -/
theorem maximality_iff {I : Type*} [Fintype I] (p : I → ℝ) (L : ℝ)
    (hL : 0 < L) (hp : interiorLevels p L) :
    (vertexList p L).card = Fintype.card I * 2 ^ Fintype.card I + 2 ↔
      separatedLevels p L := by
  exact TwoSiteVertices.vertex_count_maximal_iff hL hp

/- Theorem 2, cube-bipyramid count -/
theorem midpoint_count {I : Type*} [Fintype I] [Nonempty I] (L : ℝ) (hL : 0 < L) :
    (vertexList (fun _ : I => L / 2) L).card = 2 ^ Fintype.card I + 2 := by
  exact TwoSiteVertices.vertex_count_midpoint hL

/- Section 4, positive strict binary caterpillar inputs -/
theorem binary_tree_inputs (n : ℕ) :
    IsForwardCaterpillar n (forwardTree n) ∧
      IsReverseCaterpillar n (reverseTree n) := by
  exact TwoSiteVertices.caterpillar_inputs n

/- Section 4, actual taxon-triangle ultrametric inequalities -/
theorem ultrametric_inputs (n : ℕ) :
    IsUltrametric n (forwardTree n) ∧ IsUltrametric n (reverseTree n) := by
  exact TwoSiteVertices.caterpillar_ultrametrics n

/- Theorem 4, endpoint-only complementary pairs -/
theorem only_extrema_complement (n : ℕ) (hn : 3 ≤ n) (e f : Edge n)
    (he : treeDifference n e + treeDifference n f =
      treeDifference n (lastEdge n hn) + treeDifference n (firstEdge n hn)) :
    (e = lastEdge n hn ∧ f = firstEdge n hn) ∨
      (e = firstEdge n hn ∧ f = lastEdge n hn) := by
  exact TwoSiteVertices.tree_complementary_pair n hn e f he

/- Theorem 4, sharp phylogenetic ordinary-vertex count in reduced coordinates -/
theorem sharp_tree_count (n : ℕ) (hn : 3 ≤ n) :
    (vertexList (treeLevels n hn) (treeWidth n hn)).card =
      (n.choose 2 - 2) * 2 ^ (n.choose 2 - 2) + 2 := by
  exact TwoSiteVertices.caterpillar_vertex_count n hn

/- Theorem 5, all-even-sample median-set equality -/
theorem even_sample_medians (n : ℕ) (hn : 3 ≤ n) [Nonempty (Edge n)]
    {J : Type*} [Fintype J] (l m : J → ℝ)
    (hl : ∀ j, 1 ≤ l j) (hm : ∀ j, 1 ≤ m j)
    (j₀ : J) (hl₀ : l j₀ = 1) (hm₀ : m j₀ = 1) (x : Edge n → ℝ) :
    pairedFW (fun j e => l j * forwardTree n e)
      (fun j e => m j * reverseTree n e) x ↔
      twoSiteFW (forwardTree n) (reverseTree n) x := by
  exact TwoSiteVertices.caterpillar_even_fw_iff n hn l m hl hm j₀ hl₀ hm₀ x

/- Theorem 5, scaled observations remain positive binary trees -/
theorem scaled_binary_inputs (n : ℕ) (l m : ℝ) (hl : 0 < l) (hm : 0 < m) :
    IsForwardCaterpillar n (fun e => l * forwardTree n e) ∧
      IsReverseCaterpillar n (fun e => m * reverseTree n e) := by
  exact TwoSiteVertices.scaled_caterpillar_inputs n l m hl hm

/- Theorem 5, all observations projectively distinct -/
theorem distinct_scaled_inputs (n : ℕ) (hn : 3 ≤ n) [Nonempty (Edge n)]
    {J : Type*} (l m : J → ℝ)
    (hl : ∀ j, 0 < l j) (hm : ∀ j, 0 < m j)
    (hli : Function.Injective l) (hmi : Function.Injective m) :
    (∀ i j, i ≠ j → ¬ProjectivelyEqual
      (fun e => l i * forwardTree n e) (fun e => l j * forwardTree n e)) ∧
    (∀ i j, i ≠ j → ¬ProjectivelyEqual
      (fun e => m i * reverseTree n e) (fun e => m j * reverseTree n e)) ∧
    (∀ i j, ¬ProjectivelyEqual
      (fun e => l i * forwardTree n e) (fun e => m j * reverseTree n e)) := by
  exact TwoSiteVertices.caterpillar_samples_distinct n hn l m hl hm hli hmi

end TwoSiteVerticesChallenge
