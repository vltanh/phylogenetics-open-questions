module

public import Mathlib

@[expose] public section

namespace QuartetWERN

open scoped BigOperators

abbrev Vertex (v : ℕ) := Fin (v+1)
abbrev Edge (v : ℕ) := Vertex v × Vertex v
abbrev Switch (g : ℕ) := Fin g → Fin 3

structure Quartet (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  distinct : [a, b, c, d].Nodup

def Quartet.anchored {n : ℕ} (o x y z : Fin n) (h : [o, x, y, z].Nodup) : Quartet n :=
  ⟨o, x, y, z, h⟩

structure Network (n v g : ℕ) where
  parent : Fin v → Vertex v
  leaf : Fin n ↪ Vertex v
  bottom : Fin g → Bool → Fin v
  path : Fin g → List (Vertex v)

def Network.descends {n v g : ℕ} (N : Network n v g) : Vertex v → Vertex v → Prop :=
  Relation.ReflTransGen (fun a b => ∃ e : Fin v, a = N.parent e ∧ b = e.succ)

def Network.baseEdges {n v g : ℕ} (N : Network n v g) : Finset (Edge v) :=
  Finset.univ.image (fun e : Fin v => (N.parent e, e.succ))

def Network.numChildren {n v g : ℕ} (N : Network n v g) (u : Vertex v) : ℕ :=
  (Finset.univ.filter (fun e : Fin v => N.parent e = u)).card

def adjacent {v : ℕ} (E : Finset (Edge v)) (u w : Vertex v) : Prop :=
  (u,w) ∈ E ∨ (w,u) ∈ E

def connected {v : ℕ} (E : Finset (Edge v)) : Vertex v → Vertex v → Prop :=
  Relation.ReflTransGen (adjacent E)

def Network.Valid {n v g : ℕ} (N : Network n v g) : Prop :=
  (∀ e, N.parent e < e.succ) ∧
  N.numChildren 0 = 2 ∧
  (∀ u, N.numChildren u = 0 ↔ ∃ t, N.leaf t = u) ∧
  (∀ u, u ≠ 0 → N.numChildren u ≠ 0 →
    if ∃ i b, u = (N.bottom i b).succ then N.numChildren u = 1 else N.numChildren u = 2) ∧
  (∀ i, let a := (N.bottom i false).succ; let b := (N.bottom i true).succ
    N.numChildren a = 1 ∧ N.numChildren b = 1 ∧
    ¬ N.descends a b ∧ ¬ N.descends b a ∧
    (N.path i).head? = some a ∧ (N.path i).getLast? = some b ∧
    (N.path i).Nodup ∧ (N.path i).IsChain (adjacent N.baseEdges) ∧
    6 + (if 0 ∈ N.path i then 1 else 0) ≤ (N.path i).length) ∧
  (∀ i j, i ≠ j → ∀ u, u ∈ N.path i → u ∉ N.path j)

def Network.cut {n v g : ℕ} (N : Network n v g) (i : Fin g) (b : Bool) : Edge v :=
  let e := N.bottom i b
  (N.parent e, e.succ)

def Network.borrow {n v g : ℕ} (N : Network n v g) (i : Fin g) : Edge v :=
  ((N.bottom i false).succ, (N.bottom i true).succ)

noncomputable def Network.switched {n v g : ℕ} (N : Network n v g) (s : Switch g) :
    Finset (Edge v) := by
  classical
  exact (N.baseEdges.filter (fun e =>
    ¬ ∃ i, (s i = 1 ∧ e = N.cut i false) ∨ (s i = 2 ∧ e = N.cut i true))) ∪
      (Finset.univ.filter (fun i => s i ≠ 0)).image N.borrow

def splitDisplays {n v : ℕ} (leaf : Fin n ↪ Vertex v) (E : Finset (Edge v))
    (q : Quartet n) : Prop :=
  ∃ e ∈ E,
    connected (E.erase e) (leaf q.a) (leaf q.b) ∧
    connected (E.erase e) (leaf q.c) (leaf q.d) ∧
    ¬ connected (E.erase e) (leaf q.a) (leaf q.c)

def Network.displayed {n v g : ℕ} (N : Network n v g) (q : Quartet n) : Prop :=
  ∃ s : Switch g, splitDisplays N.leaf (N.switched s) q

def Network.displayedWith {n v g : ℕ} (N : Network n v g) (ids : Finset (Fin g))
    (q : Quartet n) : Prop :=
  ∃ s : Switch g, (∀ i ∉ ids, s i = 0) ∧ splitDisplays N.leaf (N.switched s) q

abbrev Input (n : ℕ) := List (Quartet n × ℚ)

def totalWeight {n : ℕ} (I : Input n) : ℚ := (I.map Prod.snd).sum

noncomputable def score {n : ℕ} (P : Quartet n → Prop) (I : Input n) : ℚ := by
  classical
  exact (I.map (fun x => if P x.1 then x.2 else 0)).sum

def between {n : ℕ} (rank : Fin n ≃ Fin n) (x y z : Fin n) : Prop :=
  (rank y < rank x ∧ rank x < rank z) ∨ (rank z < rank x ∧ rank x < rank y)

noncomputable def middleFlag {n : ℕ} (rank : Fin n ≃ Fin n) (x y z : Fin n) : ℕ := by
  classical
  exact if between rank x y z then 1 else 0

def doubleCount (n a : ℕ) : ℕ :=
  let s := n-2*a
  2*a*s.choose 3 + a*a*s.choose 2

def templateFactor (n a : ℕ) : ℚ :=
  ((n.choose 4 : ℚ) + (doubleCount n a : ℚ)) / (3 * (n.choose 4 : ℚ))

end QuartetWERN

namespace QuartetWERNChallenge

open QuartetWERN
open scoped BigOperators

/-- Lemma 1. A quartet can depend on at most one cycle switch. -/
theorem switchLocal {n v g : ℕ} (N : Network n v g) (valid : N.Valid) (q : Quartet n) :
    ∃ cycle : Option (Fin g), ∀ s t : Switch g,
      cycle.map s = cycle.map t →
        (splitDisplays N.leaf (N.switched s) q ↔ splitDisplays N.leaf (N.switched t) q) := by
  sorry

/-- Lemma 1. The three constant switch functions cover every displayed quartet. -/
theorem threeSwitches {n v g : ℕ} (N : Network n v g) (valid : N.Valid) (q : Quartet n) :
    N.displayed q ↔ ∃ k : Fin 3, splitDisplays N.leaf (N.switched (fun _ => k)) q := by
  sorry

/-- Theorem 2, forward direction. The anchored quartets of a WERN network
are simultaneously nonalternating in a circular order starting at the anchor. -/
theorem anchoredOrder {n v g : ℕ} (N : Network n v g) (valid : N.Valid) (o : Fin n) :
    ∃ rank : Fin n ≃ Fin n, rank o = 0 ∧
      ∀ (x y z : Fin n) (h : [o, x, y, z].Nodup),
        N.displayed (Quartet.anchored o x y z h) → ¬ between rank x y z := by
  sorry

/-- Theorem 2, reverse direction. Mark the anchor as a bottom vertex in the cycle. -/
theorem anchoredSaturation {n : ℕ} (taxa : 6 ≤ n)
    (o : Fin n) (rank : Fin n ≃ Fin n) (first : rank o = 0) :
    ∃ (v : ℕ) (N : Network n v 1), N.Valid ∧
      ∀ (x y z : Fin n) (h : [o, x, y, z].Nodup),
        N.displayed (Quartet.anchored o x y z h) ↔ ¬ between rank x y z := by
  sorry

/-- Theorem 2, per-constraint score in the reduction from Betweenness. -/
theorem betweenPairScore {n : ℕ} (rank : Fin n ≃ Fin n)
    (x y z : Fin n) (distinct : [x, y, z].Nodup) :
    (1 - middleFlag rank y x z) + (1 - middleFlag rank z x y) =
      1 + middleFlag rank x y z := by
  sorry

/-- Theorem 3, finite arithmetic inequality on the number of double supports. -/
theorem templateCount (n : ℕ) (taxa : 6 ≤ n) :
    44 * n.choose 4 ≤ 81 * doubleCount n (n/6) := by
  sorry

/-- Theorem 3. The single-gall approximation and its uniform constant. -/
theorem templateBound {n : ℕ} (taxa : 6 ≤ n) (I : Input n)
    (weights : ∀ x ∈ I, 0 ≤ x.2) :
    ∃ (v : ℕ) (N : Network n v 1), N.Valid ∧
      (125/243 : ℚ) * totalWeight I ≤ templateFactor n (n/6) * totalWeight I ∧
      templateFactor n (n/6) * totalWeight I ≤ score N.displayed I := by
  sorry

/-- Theorem 4, additivity on vertex-disjoint candidate paths.
Disabled cycles keep the genetic edge choices in the common subdivision. -/
theorem additiveGains {n v g : ℕ} (N : Network n v g) (valid : N.Valid)
    (ids : Finset (Fin g)) (I : Input n) :
    score (N.displayedWith ids) I =
      score (N.displayedWith ∅) I +
      ∑ i ∈ ids, (score (N.displayedWith {i}) I - score (N.displayedWith ∅) I) := by
  sorry

end QuartetWERNChallenge
