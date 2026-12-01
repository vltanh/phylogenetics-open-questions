module
public import Mathlib
public section
-- BEGIN SHARED DEFINITIONS
namespace RelativeTriplets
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
    ∃ v ∈ N.V, let reach := Relation.ReflTransGen (fun a b => (a,b) ∈ S)
                reach v (N.leaf t.1) ∧ reach v (N.leaf t.2.1) ∧ ¬reach v (N.leaf t.2.2)

noncomputable def score (N : Network) (T : Finset Triple) := (T.filter (displayed N)).card

noncomputable def full (k n : ℕ) : ℕ :=
  sSup {v | ∃ N : Network, Valid N n k ∧ score N (profile n) = v}

noncomputable def fraction (k n : ℕ) : ℝ := (full k n : ℝ) / (profile n).card
noncomputable def tau (k : ℕ) : ℝ := sInf {v | ∃ n ≥ 3, fraction k n = v}
def levelOne : ℝ := 2*(Real.sqrt 3 - 1)/3

structure Instance where
  n : ℕ
  obs : Finset Triple

def Instance.valid (I : Instance) := 3 ≤ I.n ∧ I.obs.Nonempty ∧ I.obs ⊆ profile I.n
noncomputable def opt (k : ℕ) (I : Instance) : ℝ :=
  sSup {v | ∃ N : Network, Valid N I.n k ∧ v = (score N I.obs : ℝ) / I.obs.card}

structure Weighted extends Instance where
  w : Triple → ℚ

def Weighted.valid (I : Weighted) := I.toInstance.valid ∧ ∀ t ∈ I.obs, 0 < I.w t
noncomputable def wopt (k : ℕ) (I : Weighted) : ℝ :=
  sSup {v | ∃ N : Network, Valid N I.n k ∧
    v = (∑ t ∈ I.obs.filter (displayed N), (I.w t : ℝ)) / ∑ t ∈ I.obs, (I.w t : ℝ)}

-- The nullary symbols have distinct occurrence identifiers and arbitrary labels.
inductive Term
  | leaf (id lab : ℕ)
  | up (lab : ℕ) (t : Term)
  | fork (lab : ℕ) (l r : Term)

def Term.leaves : Term → List ℕ
  | .leaf x _ => [x]
  | .up _ t => t.leaves
  | .fork _ l r => l.leaves ++ r.leaves

structure Automaton (s : ℕ) where
  leaf : ℕ → Fin 4 → Fin s
  up : ℕ → Fin s → Fin s
  fork : ℕ → Fin s → Fin s → Fin s
  accept : Fin s → Bool

def Automaton.run {s} (A : Automaton s) (marks : ℕ → Fin 4) : Term → Fin s
  | .leaf x lab => A.leaf lab (marks x)
  | .up lab t => A.up lab (A.run marks t)
  | .fork lab l r => A.fork lab (A.run marks l) (A.run marks r)

def answer {s} (A : Automaton s) (t : Term) (x y z : ℕ) :=
  A.accept (A.run (fun a => if a = x then 1 else if a = y then 2 else if a = z then 3 else 0) t)

def runs (c : ℕ → ℕ) (i : ℕ) (xs : List ℕ) : ℕ :=
  ((xs.zip (none :: xs.map some)).filter fun (a,b) =>
    decide (c a = i ∧ b.map c ≠ some i)).length

def inDifferent (c : ℕ → ℕ) (x y z : ℕ) := c x ≠ c y ∧ c x ≠ c z ∧ c y ≠ c z

def compressed {s} (A : Automaton s) (t : Term) (sel : Finset ℕ) (η : ℝ) : Prop :=
  ∃ c h : ℕ → ℕ,
    ((sel.image c).card : ℝ) ≤ 2/η+1 ∧
    (∀ i, ((sel.filter (fun a => c a = i)).card : ℝ) ≤ 2*η*sel.card ∧
      runs c i (t.leaves.filter (fun a => decide (a ∈ sel))) ≤ 3) ∧
    (∀ a ∈ sel, h a < s^(3*max 1 (s^2))) ∧
    ∀ x ∈ sel, ∀ y ∈ sel, ∀ z ∈ sel, inDifferent c x y z →
    ∀ x' ∈ sel, ∀ y' ∈ sel, ∀ z' ∈ sel,
       (c x,h x) = (c x',h x') → (c y,h y) = (c y',h y') →
       (c z,h z) = (c z',h z') → answer A t x y z = answer A t x' y' z'

abbrev Vec (p : ℕ) := Fin 4 → ZMod p
def sampler (p j : ℕ) [NeZero p] (x y : Vec p) :=
  (∑ i, x i * y i).val < j

-- Binary encodings and a deterministic one-tape machine for polynomial reductions.
abbrev Bits := List Bool
def enc (xs : List ℕ) : Bits :=
  xs.flatMap fun x => ((Nat.digits 2 x).flatMap fun b => [true, decide (b = 1)]) ++ [false]
def tripCode (t : Triple) : List ℕ := [t.1,t.2.1,t.2.2]
noncomputable def codeI (I : Instance) := enc (I.n :: List.range I.n ++ (I.obs.sort (· ≤ ·)).flatMap tripCode)
noncomputable def codeW (I : Weighted) := enc (I.n :: List.range I.n ++ (I.obs.sort (· ≤ ·)).flatMap
  (fun t => tripCode t ++ [(I.w t).num.natAbs,(I.w t).den]))
noncomputable def codeN (N : Network) (n : ℕ) := enc (N.root :: N.arcs.length ::
  (N.arcs.flatMap fun (a,b) => [a,b]) ++ (List.range n).map N.leaf)

abbrev Symbol := Option Bool
structure Machine where
  states : ℕ
  start : Fin states
  table : Fin states → Symbol → Option (Fin states × Symbol × Bool)
structure Config (s : ℕ) where
  state : Fin s
  left : List Symbol
  right : List Symbol

def step (M : Machine) (z : Config M.states) : Option (Config M.states) := do
  let (q,a,rightward) ← M.table z.state (z.right.head?.join)
  let tail := z.right.drop 1
  if rightward then return ⟨q,a::z.left,tail⟩
  else return ⟨q,z.left.drop 1,z.left.head?.join :: a :: tail⟩

def execute (M : Machine) : ℕ → Config M.states → Option Bits
  | 0, _ => none
  | n+1, z => match step M z with
    | none => some ((z.right.takeWhile Option.isSome).filterMap id)
    | some z' => execute M n z'

def polynomial (f : Bits → Bits) : Prop :=
  ∃ M : Machine, ∃ c d : ℕ, ∀ x, execute M (c*(x.length+1)^d+1)
    ⟨M.start,[],x.map some⟩ = some (f x)

abbrev CNF := List (List (ℕ × Bool))
def sat (F : CNF) := ∃ a : ℕ → Bool, ∀ C ∈ F, ∃ l ∈ C, a l.1 = l.2
def codeF (F : CNF) := enc (F.flatMap fun C =>
  C.length :: C.flatMap fun (x,b) => [x,if b then 1 else 0])

structure UGEdge (r : ℕ) where
  u : ℕ
  v : ℕ
  perm : Equiv.Perm (Fin r)
structure Game (r : ℕ) where
  n : ℕ
  edges : List (UGEdge r)

def Game.valid {r} (G : Game r) := G.edges ≠ [] ∧ ∀ e ∈ G.edges, e.u < G.n ∧ e.v < G.n
noncomputable def gameValue {r} (G : Game r) : ℝ :=
  sSup {v | ∃ a : ℕ → Fin r, v =
    (((G.edges.filter fun e => decide (e.perm (a e.u) = a e.v)).length : ℝ) / G.edges.length)}
def codeG {r} (G : Game r) := enc (G.n :: r :: G.edges.flatMap fun e =>
  e.u :: e.v :: (List.ofFn fun i : Fin r => (e.perm i).val))

def satGap {A : Type} (code : A → Bits) (valid yes no : A → Prop) : Prop :=
  ∃ f : Bits → Bits, polynomial f ∧ ∀ F : CNF, ∃ a,
    code a = f (codeF F) ∧ valid a ∧ (sat F → yes a) ∧ (¬sat F → no a)
def UGC : Prop := ∀ δ η : ℝ, 0 < δ → 0 < η →
  ∃ r ≥ 2, satGap (@codeG r) Game.valid (fun G => 1-δ ≤ gameValue G)
    (fun G => gameValue G ≤ η)
def approximation (k : ℕ) (r : ℝ) : Prop :=
  ∃ f : Bits → Bits, polynomial f ∧ ∀ I : Instance, I.valid →
    ∃ N : Network, Valid N I.n k ∧ codeN N I.n = f (codeI I) ∧
      r*opt k I ≤ (score N I.obs : ℝ)/I.obs.card


def uniformTerm {m : ℕ} (k C : ℕ) (η : ℝ) (π : Equiv.Perm (Fin m))
    (N : Network) (n : ℕ) (mark : Fin m → Fin n) : Prop :=
  Valid N n k ∧ Function.Injective mark ∧ ∃ col ty : ℕ → ℕ,
    (((range m).image col).card : ℝ) ≤ 2/η+1 ∧
    (∀ j, (((range m).filter (fun a => col a = j)).card : ℝ) ≤ 2*η*m ∧
      runs col j (List.ofFn fun i : Fin m => (π i).val) ≤ 3) ∧
    (∀ i : Fin m, ty i.val < C) ∧
    ∀ a b c a' b' c' : Fin m, inDifferent col a.val b.val c.val →
    (col a.val,ty a.val) = (col a'.val,ty a'.val) →
    (col b.val,ty b.val) = (col b'.val,ty b'.val) →
    (col c.val,ty c.val) = (col c'.val,ty c'.val) →
    (displayed N ((mark a).val,(mark b).val,(mark c).val) ↔
      displayed N ((mark a').val,(mark b').val,(mark c').val))

def gadgetWeight (d a b c : ℕ) : ℝ :=
  ∑ j ∈ range d, let h := 3^j
                 if a/(3*h) = b/(3*h) ∧ b/(3*h) = c/(3*h) ∧
                    a/h%3 = 0 ∧ b/h%3 = 1 ∧ c/h%3 = 2 then
                   1 / ((d : ℝ)*3^(d-j-1)*(h:ℝ)^3) else 0

noncomputable def orderValue (k C d : ℕ) (η : ℝ) (π : Equiv.Perm (Fin (3^d))) : ℝ :=
  sSup (insert 0 {v | ∃ (n : ℕ) (N : Network) (mark : Fin (3^d) → Fin n),
    uniformTerm k C η π N n mark ∧ v =
    ∑ a : Fin (3^d), ∑ b : Fin (3^d), ∑ c : Fin (3^d),
      if displayed N ((mark a).val,(mark b).val,(mark c).val) then
        gadgetWeight d a.val b.val c.val else 0})
\nend RelativeTriplets
-- END SHARED DEFINITIONS

namespace RelativeTripletsChallenge
open Finset
open scoped Classical BigOperators
open RelativeTriplets

/-- Theorem 1, published tree and level-one algorithms and exact constants. -/
theorem published_constants : tau 0 = 1/3 ∧ tau 1 = levelOne ∧
    (∀ n ≥ 3, levelOne < fraction 1 n) ∧ approximation 0 (1/3) ∧ approximation 1 levelOne := by
  sorry

/-- Theorem 1, polynomial approximation at every fixed level. -/
theorem constructive (k : ℕ) (e : ℝ) (he : 0 < e) :
    approximation k (tau k-e) := by
  sorry

/-- Lemma 2, constant-state marked-leaf compression. -/
theorem term_partition {s : ℕ} (A : Automaton s) (t : Term) (sel : Finset ℕ)
    (hd : t.leaves.Nodup) (hs : sel ⊆ t.leaves.toFinset)
    (η : ℝ) (hη : 0 < η ∧ η < 1) (hm : 2 ≤ η*sel.card) :
    compressed A t sel η := by
  sorry

/-- Lemma 3, expected score under a prescribed random order for any fixed type bound. -/
theorem prescribed_order (k C : ℕ) (e : ℝ) (he : 0 < e) :
    ∃ (η : ℝ), 0 < η ∧ η < 1 ∧ ∃ d ≥ 1,
    (∑ π : Equiv.Perm (Fin (3^d)), orderValue k C d η π) /
      (Fintype.card (Equiv.Perm (Fin (3^d))) : ℝ) ≤ tau k+e := by
  sorry

/-- Theorem 4, weighted tree-completeness and network-soundness reduction from satisfiability under UGC. -/
theorem weighted_gap (ugc : UGC) (k : ℕ) (e : ℝ) (he : 0 < e) :
    satGap codeW Weighted.valid (fun I => 1-e ≤ wopt 0 I) (fun I => wopt k I ≤ tau k+e) := by
  sorry

/-- Lemma 5, discrepancy of the dot-product sampler. -/
theorem rectangle (p : ℕ) [Fact p.Prime] (w : ℝ) (hw : 0 ≤ w ∧ w ≤ 1)
    (X Y Z : Finset (Vec p)) :
    |((X ×ˢ (Y ×ˢ Z)).filter (fun t => sampler p ⌊(p:ℝ)*w⌋₊ t.1 t.2.1)).card /
       ((p:ℝ)^4)^3 - w*(X.card*Y.card*Z.card : ℕ)/((p:ℝ)^4)^3| ≤ 2/(p:ℝ) := by
  sorry

/-- Lemma 6, polynomial deterministic conversion to distinct unweighted triplets. -/
theorem distinct_observations (k : ℕ) (e : ℝ) (he : 0 < e ∧ e < 1) :
    ∃ f : Bits → Bits, polynomial f ∧ ∀ I : Weighted, I.valid → ∃ J : Instance,
      J.valid ∧ codeI J = f (codeW I) ∧ |opt k J-wopt k I| ≤ e ∧ |opt 0 J-wopt 0 I| ≤ e := by
  sorry

/-- Corollary 7, distinct unweighted hardness at the full-profile threshold. -/
theorem unweighted_gap (ugc : UGC) (k : ℕ) (e : ℝ) (he : 0 < e) :
    satGap codeI Instance.valid (fun I => 1-e ≤ opt 0 I) (fun I => opt k I ≤ tau k+e) := by
  sorry

/-- Corollary 7, supremum of polynomial-time ratios relative to optimum. -/
theorem optimal_ratio (ugc : UGC) (noSAT : ¬∃ f : Bits → Bits, polynomial f ∧
    ∀ F : CNF, (sat F ↔ f (codeF F) = [true])) (k : ℕ) :
    sSup {r : ℝ | approximation k r} = tau k := by
  sorry

end RelativeTripletsChallenge
