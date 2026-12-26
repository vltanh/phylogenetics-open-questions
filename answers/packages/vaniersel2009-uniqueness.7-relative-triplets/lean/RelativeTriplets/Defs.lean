module
public import Mathlib
@[expose] public section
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
    ∃ v ∈ N.V,
      let reach := Relation.ReflTransGen (fun a b => (a,b) ∈ S)
      reach v (N.leaf t.1) ∧ reach v (N.leaf t.2.1) ∧ ¬reach v (N.leaf t.2.2)

noncomputable def score (N : Network) (T : Finset Triple) := (T.filter (displayed N)).card

noncomputable def full (k n : ℕ) : ℕ :=
  sSup {v | ∃ N : Network, Valid N n k ∧ score N (profile n) = v}

noncomputable def fraction (k n : ℕ) : ℝ := (full k n : ℝ) / (profile n).card
noncomputable def tau (k : ℕ) : ℝ := sInf {v | ∃ n ≥ 3, fraction k n = v}
noncomputable def levelOne : ℝ := 2*(Real.sqrt 3 - 1)/3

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

inductive Piece (h : ℕ)
  | slot (i : Fin h)
  | leaf (id lab : ℕ)
  | up (lab : ℕ) (t : Piece h)
  | fork (lab : ℕ) (l r : Piece h)

def Piece.plug {h : ℕ} (trees : Fin h → Term) : Piece h → Term
  | .slot i => trees i
  | .leaf id lab => .leaf id lab
  | .up lab t => .up lab (t.plug trees)
  | .fork lab l r => .fork lab (l.plug trees) (r.plug trees)

def Piece.run {s h : ℕ} (A : Automaton s) (marks : ℕ → Fin 4) (states : Fin h → Fin s) :
    Piece h → Fin s
  | .slot i => states i
  | .leaf id lab => A.leaf lab (marks id)
  | .up lab t => A.up lab (t.run A marks states)
  | .fork lab l r => A.fork lab (l.run A marks states) (r.run A marks states)

abbrev MarkedType (s h : ℕ) := Fin 3 → (Fin h → Fin s) → Fin s

def Piece.markedType {s h : ℕ} (piece : Piece h) (A : Automaton s)
    (marked : ℕ) : MarkedType s h :=
  fun i states =>
    piece.run A (fun id => if id = marked then i.succ else 0) states

abbrev Vec (p : ℕ) := Fin 4 → ZMod p
def sampler (p j : ℕ) [NeZero p] (x y : Vec p) :=
  (∑ i, x i * y i).val < j

-- Binary encodings and a deterministic one-tape machine for polynomial reductions.
abbrev Bits := List Bool
def enc (xs : List ℕ) : Bits :=
  xs.flatMap fun x => ((Nat.digits 2 x).flatMap fun b => [true, decide (b = 1)]) ++ [false]
def tripCode (t : Triple) : List ℕ := [t.1,t.2.1,t.2.2]
def tripLe (a b : Triple) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧
    (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2))))

noncomputable def codeI (I : Instance) := enc (I.n :: List.range I.n ++ (I.obs.toList.mergeSort tripLe).flatMap tripCode)
noncomputable def codeW (I : Weighted) := enc (I.n :: List.range I.n ++ (I.obs.toList.mergeSort tripLe).flatMap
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

noncomputable def gadgetWeight (d a b c : ℕ) : ℝ :=
  ∑ j ∈ range d, let h := 3^j
                 if a/(3*h) = b/(3*h) ∧ b/(3*h) = c/(3*h) ∧
                    a/h%3 = 0 ∧ b/h%3 = 1 ∧ c/h%3 = 2 then
                   1 / ((d : ℝ)*3^(d-j-1)*(h:ℝ)^3) else 0

noncomputable def orderValue (k C d : ℕ) (η : ℝ) (π : Equiv.Perm (Fin (3^d))) : ℝ :=
  sSup (insert (0 : ℝ) {v | ∃ (n : ℕ) (N : Network) (mark : Fin (3^d) → Fin n),
    uniformTerm k C η π N n mark ∧ v =
    ∑ a : Fin (3^d), ∑ b : Fin (3^d), ∑ c : Fin (3^d),
      if displayed N ((mark a).val,(mark b).val,(mark c).val) then
        gadgetWeight d a.val b.val c.val else 0})
end RelativeTriplets
