module
public import Mathlib
@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace TripletGuarantees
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

def sideBound (k : ℕ) := 5*k-1

noncomputable def rail (k : ℕ) (b : ℝ) : ℝ :=
  let f := 1-k*b
  1 - (2*k*b^2*(1-b)+f^2*k*b+(2/3:ℝ)*f^3)/(1-k*b^3)

noncomputable def peeled (k : ℕ) : ℝ :=
  let s := sideBound k
  (3*(s:ℝ)^2-s)/(3*((4*s).choose 3 : ℝ))

/-- A two-vertex generator with two parallel arcs represents the ordinary triangle. -/
def isGenerator (g : Graph) (k : ℕ) : Prop :=
  rooted g ∧ 2 ≤ g.V.card ∧ (∀ v ∈ g.V, connectedOn g (g.V.erase v)) ∧
  (∀ v ∈ g.V, v ≠ g.root →
    (g.indeg v = 1 ∧ g.outdeg v = 2) ∨ (g.indeg v = 2 ∧ g.outdeg v ≤ 1)) ∧
  (g.V.filter (fun v => g.indeg v = 2)).card ≤ k

abbrev Side := Sum ℕ ℕ

def sinks (g : Graph) := g.V.filter (fun v => g.outdeg v = 0)
def sides (g : Graph) : Finset Side :=
  ((range g.arcs.length).image Sum.inl) ∪ ((sinks g).image Sum.inr)

def decorated (g : Graph) (x : List Side) : Network :=
  let z := g.V.sup id + 1
  let fork := fun i => z+2*i
  let tip := fun i => z+2*i+1
  let ids := List.range x.length
  let parentEdges := g.arcs.zipIdx.flatMap (fun q =>
    let js := ids.filter (fun i => x[i]? == some (.inl q.2))
    let path := q.1.1 :: (js.map fork ++ [q.1.2])
    path.zip path.tail)
  let attachments := x.zipIdx.map (fun q =>
    ((match q.1 with | .inl _ => fork q.2 | .inr v => v),tip q.2))
  let E := parentEdges ++ attachments
  { V := g.V ∪ (E.map Prod.fst).toFinset ∪ (E.map Prod.snd).toFinset,
    root := g.root, arcs := E, leaf := tip }

noncomputable def coef (g : Graph) (s t u : Side) : ℕ :=
  score (decorated g [s,t,u]) (profile 3) - 1

noncomputable def repeatCoef (g : Graph) (s t : Side) : ℕ :=
  match s with
  | .inl _ => if s = t then 0 else coef g s s t
  | .inr _ => 0

def pairs : List ℕ → ℕ
  | [] => 0
  | a :: xs => a*xs.sum + pairs xs

def validParts (g : Graph) (n : ℕ) (parts : Side → List ℕ) : Prop :=
  (∑ s ∈ sides g, (parts s).sum) = n ∧
  (∀ s ∈ sides g, ∀ a ∈ parts s, 0 < a ∧ a < n) ∧
  (∀ v ∈ sinks g, (parts (.inr v)).length = 1)

noncomputable def localBonus (g : Graph) (k : ℕ) (parts : Side → List ℕ) : ℕ :=
  let S := sides g
  let w := fun s => (parts s).sum
  ((∑ s ∈ S, ∑ t ∈ S, ∑ u ∈ S,
      if s ≠ t ∧ t ≠ u ∧ s ≠ u then coef g s t u * w s * w t * w u else 0)/6) +
  (∑ s ∈ S, ∑ t ∈ S, repeatCoef g s t * pairs (parts s) * w t) +
  (∑ s ∈ S, ((parts s).map (bonus k)).sum)

def simplex (S : Finset Side) (w : Side → ℝ) : Prop :=
  (∀ s ∈ S, 0 ≤ w s) ∧ (∑ s ∈ S, w s) = 1

noncomputable def numerator (g : Graph) (I : Finset Side) (w : Side → ℝ) : ℝ :=
  let S := sides g
  (∑ s ∈ S, ∑ t ∈ S, ∑ u ∈ S,
    if s ≠ t ∧ t ≠ u ∧ s ≠ u then (coef g s t u : ℝ)*w s*w t*w u else 0)/6 +
  (∑ s ∈ S \ I, (w s)^2*(∑ t ∈ S, (repeatCoef g s t : ℝ)*w t))/2

noncomputable def ratios (k : ℕ) : Set ℝ :=
  insert 0 {z | ∃ g I w, isGenerator g k ∧ I ⊆ sides g ∧
    (sinks g).image Sum.inr ⊆ I ∧ simplex (sides g) w ∧
    z = numerator g I w / (1-∑ s ∈ I, (w s)^3)}

end TripletGuarantees
-- END SHARED DEFINITIONS
