module
public import Mathlib
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace ExactLevelTwo
open Finset
open scoped Classical BigOperators

structure Graph where
  V : Finset ℕ
  root : ℕ
  arcs : List (ℕ × ℕ)

def Graph.rel (g : Graph) (a b : ℕ) := (a,b) ∈ g.arcs
def Graph.indeg (g : Graph) (v : ℕ) := (g.arcs.filter (fun e => e.2 == v)).length
def Graph.outdeg (g : Graph) (v : ℕ) := (g.arcs.filter (fun e => e.1 == v)).length
def Graph.anc (g : Graph) := Relation.ReflTransGen g.rel

def rooted (g : Graph) : Prop :=
  g.root ∈ g.V ∧ g.indeg g.root = 0 ∧ g.outdeg g.root = 2 ∧
  (∀ e ∈ g.arcs, e.1 ∈ g.V ∧ e.2 ∈ g.V) ∧
  (∀ v ∈ g.V, g.anc g.root v) ∧
  (∀ v ∈ g.V, ¬Relation.TransGen g.rel v v)

def connectedOn (g : Graph) (C : Finset ℕ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, Relation.ReflTransGen
    (fun a b => a ∈ C ∧ b ∈ C ∧ (g.rel a b ∨ g.rel b a)) u v

def block (g : Graph) (C : Finset ℕ) : Prop :=
  3 ≤ C.card ∧ C ⊆ g.V ∧ connectedOn g C ∧ ∀ v ∈ C, connectedOn g (C.erase v)

def levelAtMost (g : Graph) (k : ℕ) : Prop :=
  ∀ C, block g C → (C.filter (fun v => g.indeg v = 2)).card ≤ k

def reduced (g : Graph) : Prop :=
  ∀ C, block g C → (∀ D, block g D → C ⊆ D → D = C) →
    3 ≤ (g.arcs.filter (fun e => decide (e.1 ∈ C ∧ e.2 ∉ C))).length

structure Network extends Graph where
  leaf : ℕ → ℕ

def Valid (N : Network) (n k : ℕ) : Prop :=
  let G := N.toGraph
  rooted G ∧ G.arcs.Nodup ∧ reduced G ∧ levelAtMost G k ∧
    Set.InjOn N.leaf (↑(range n) : Set ℕ) ∧
    (range n).image N.leaf = G.V.filter (fun v => G.outdeg v = 0) ∧
    ∀ v ∈ G.V, v ≠ G.root →
      (G.indeg v = 1 ∧ (G.outdeg v = 0 ∨ G.outdeg v = 2)) ∨
      (G.indeg v = 2 ∧ G.outdeg v = 1)

abbrev Triple := ℕ × ℕ × ℕ

def profile (n : ℕ) : Finset Triple :=
  (((range n) ×ˢ ((range n) ×ˢ (range n))).filter
    (fun t => t.1 < t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1))

def displayed (N : Network) (t : Triple) : Prop :=
  ∃ S : Finset (ℕ × ℕ), S ⊆ N.arcs.toFinset ∧
    (∀ v ∈ N.V, v ≠ N.root → (S.filter (fun e => e.2 = v)).card = 1) ∧
    ∃ v ∈ N.V,
      let reach := Relation.ReflTransGen (fun a b => (a,b) ∈ S)
      reach v (N.leaf t.1) ∧ reach v (N.leaf t.2.1) ∧ ¬reach v (N.leaf t.2.2)

noncomputable def score (N : Network) (T : Finset Triple) := (T.filter (displayed N)).card

noncomputable def full (k n : ℕ) : ℕ :=
  sSup {v | ∃ N : Network, Valid N n k ∧ score N (profile n) = v}

noncomputable def bonus (k n : ℕ) : ℕ := full k n - n.choose 3

noncomputable def fraction (k n : ℕ) : ℝ := (full k n : ℝ) / (3*n.choose 3)

noncomputable def tau (k : ℕ) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ ∀ n, 3 ≤ n → ∀ T ⊆ profile n, T.Nonempty →
    ∃ N : Network, Valid N n k ∧ p*T.card ≤ (score N T : ℝ)}

/-- Each shape uses edge-side indices first and sink indices last. -/
inductive Shape where | l1 | l2a | l2b | l2c | l2d deriving DecidableEq

def Shape.arcs : Shape → List (ℕ × ℕ)
  | .l1 => [(0,1),(0,1)]
  | .l2a => [(0,1),(0,2),(1,2),(1,3),(2,3)]
  | .l2b => [(0,1),(0,3),(1,2),(1,4),(2,3),(2,4)]
  | .l2c => [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4)]
  | .l2d => [(0,1),(0,3),(1,2),(1,2),(2,3)]

def Shape.sinkList : Shape → List ℕ
  | .l1 => [1]
  | .l2a | .l2d => [3]
  | .l2b | .l2c => [3,4]

def Shape.sides (g : Shape) := range (g.arcs.length+g.sinkList.length)

def marked (g : Shape) (x : List ℕ) : Network :=
  let z := 10
  let fork := fun i => z+2*i
  let tip := fun i => z+2*i+1
  let ids := List.range x.length
  let parentEdges := g.arcs.zipIdx.flatMap (fun q =>
    let js := ids.filter (fun i => x[i]? == some q.2)
    let path := q.1.1 :: (js.map fork ++ [q.1.2])
    path.zip path.tail)
  let attachments := x.zipIdx.map (fun q =>
    ((if q.1 < g.arcs.length then fork q.2 else g.sinkList[q.1-g.arcs.length]!),tip q.2))
  let E := parentEdges ++ attachments
  { V := (E.map Prod.fst).toFinset ∪ (E.map Prod.snd).toFinset,
    root := 0, arcs := E, leaf := tip }

noncomputable def coeff (g : Shape) (s t u : ℕ) : ℕ :=
  score (marked g [s,t,u]) (profile 3) - 1

def admissible (g : Shape) (I : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  I ⊆ g.sides ∧ (∀ s ∈ g.sides, g.arcs.length ≤ s → s ∈ I) ∧
  (∀ s ∈ g.sides, 0 ≤ w s) ∧ (∑ s ∈ g.sides, w s) = 1

noncomputable def sixA (g : Shape) (I : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  let S := g.sides
  (∑ s ∈ S, ∑ t ∈ S, ∑ u ∈ S, if s ≠ t ∧ t ≠ u ∧ s ≠ u then
       (coeff g s t u : ℝ)*w s*w t*w u else 0) +
   3*(∑ s ∈ S \ I, ∑ t ∈ S, if s ≠ t then (coeff g s s t : ℝ)*(w s)^2*w t else 0)

def denom (I : Finset ℕ) (w : ℕ → ℝ) : ℝ := 1-∑ s ∈ I, (w s)^3

noncomputable def ratios : Set ℝ :=
  {v | ∃ g I w, admissible g I w ∧ v = sixA g I w / denom I w}

def core (a b c d : ℝ) : ℝ :=
  (6*(a*b*c+2*a*b*d+2*a*c*d+b*c*d)+3*(a^2*(c+d)+b^2*d+c^2*d))/(1-d^3)

def coreValues : Set ℝ :=
  {v | ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a+b+c+d=1 ∧ v=core a b c d}

def P (x : ℝ) : ℝ := 18*x^6+210*x^5+731*x^4-1888*x^3+360*x^2+608*x-208

def Q (z : ℝ) : ℝ :=
  59049*z^6-5095710*z^5+110524257*z^4+207716616*z^3-212930640*z^2-6938112*z+21413824

def isolated (z : ℝ) : Prop :=
  61042643/10^8 < z ∧ z < 61042645/10^8 ∧ Q z = 0

end ExactLevelTwo
-- END SHARED DEFINITIONS

namespace ExactLevelTwoChallenge
open Set Finset ExactLevelTwo
open scoped Classical BigOperators

theorem critical_parameter : ∃! p : ℝ, 1/2 < p ∧ p < 2/3 ∧ P p = 0 := by
  sorry

theorem root_isolation : ∃! z : ℝ, isolated z := by
  sorry

theorem sharp_root_bracket (z : ℝ) (hz : isolated z) :
    610426439486258/10^15 < z ∧ z < 610426439486260/10^15 := by
  sorry

theorem rational_core_witness : (8312/10000 : ℝ) < core (387/1000) (67/1000) (260/1000) (286/1000) := by
  sorry

theorem core_side_optimization (p r d : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr : r ∈ Icc 0 (1-p)) (hd : 0 ≤ d) (hd₁ : d < 1) :
    let rMax := min (1-p) ((2-p)/4)
    0 ≤ rMax ∧ rMax ≤ 1-p ∧
    core ((1-d)*p) ((1-d)*(1-p-r)) ((1-d)*r) d ≤
      core ((1-d)*p) ((1-d)*(1-p-rMax)) ((1-d)*rMax) d := by
  sorry

theorem side_convex_bound {ι : Type} (children : Finset ι)
    (size : ι → ℝ) (hsize : ∀ i ∈ children, 0 ≤ size i)
    (beta L : ℝ) (hbeta : 0 ≤ beta) :
    let total := ∑ i ∈ children, size i
    (∑ i ∈ children, (beta*(size i)^3 - L*(size i)^2/2)) ≤
      max 0 (beta*total^3 - L*total^2/2) := by
  sorry

theorem bernstein_cubic_nonpositive {ι : Type} (vertices : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ vertices, 0 ≤ x i) (polar : ι → ι → ι → ℝ)
    (certificate : ∀ i ∈ vertices, ∀ j ∈ vertices, ∀ k ∈ vertices, polar i j k ≤ 0) :
    (∑ i ∈ vertices, ∑ j ∈ vertices, ∑ k ∈ vertices, polar i j k * x i * x j * x k) ≤ 0 := by
  sorry

theorem ratio_bound_of_certificate (bound : ℝ) (hbound : 0 ≤ bound)
    (certificate : ∀ g I w, admissible g I w → sixA g I w ≤ bound*denom I w) :
    ∀ v ∈ ratios, v ≤ bound := by
  sorry

theorem exact_constant_of_ratio_certificate (z : ℝ) (hz : isolated z)
    (reduction : IsGreatest ratios (3*tau 2-1))
    (upper : ∀ v ∈ ratios, v ≤ 3*z-1)
    (attainment : 3*z-1 ∈ ratios) : isolated (tau 2) := by
  sorry

theorem finite_guarantee_of_positive (positive : 0 < tau 2)
    (n : ℕ) (hn : 3 ≤ n) (T : Finset Triple) (subset : T ⊆ profile n) (nonempty : T.Nonempty) :
    ∃ N : Network, Valid N n 2 ∧ tau 2 * (T.card : ℝ) ≤ score N T := by
  sorry

end ExactLevelTwoChallenge
