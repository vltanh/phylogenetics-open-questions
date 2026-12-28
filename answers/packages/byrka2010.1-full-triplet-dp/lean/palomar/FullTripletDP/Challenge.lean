import Mathlib

namespace FullTripletDP

-- BEGIN SHARED DEFINITIONS
/-- Binomial counts, specified by their elementary counting recurrences. -/
def choose2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => choose2 n + n

def choose3 : ℕ → ℕ
  | 0 => 0
  | n + 1 => choose3 n + choose2 n

/-- Products of the masses of distinct, ordered-along-the-side attachments. -/
def pairMass : List ℕ → ℕ
  | [] => 0
  | a :: xs => a * xs.sum + pairMass xs

structure Side where
  label : ℕ
  children : List (ℕ × ℕ)
  deriving DecidableEq

def Side.sizes (s : Side) : List ℕ := s.children.map Prod.fst
def Side.mass (s : Side) : ℕ := s.sizes.sum
def Side.gain (s : Side) : ℕ := (s.children.map Prod.snd).sum
def Side.innerPairs (s : Side) : ℕ := (s.sizes.map choose2).sum
def Side.outerPairs (s : Side) : ℕ := pairMass s.sizes

def massTotal (xs : List Side) : ℕ := (xs.map Side.mass).sum

def sideSum (f : Side → ℕ) (xs : List Side) : ℕ := (xs.map f).sum

def sidePairs (f : Side → Side → ℕ) : List Side → ℕ
  | [] => 0
  | x :: xs => sideSum (f x) xs + sidePairs f xs

/-- Multiplicities are `1 + two` or `1 + three`. The arguments of `two`
identify the side containing two distinct attachments and the other side.
`three` is read in the order of the three sides in the list. -/
structure Multiplicities where
  two : ℕ → ℕ → ℕ
  three : ℕ → ℕ → ℕ → ℕ

/-- Direct enumeration by disjoint allocation categories: all leaves on the
first side; all on later sides; two on the first side; two on a later side;
and three different sides. Inside one attachment the sole cross-attachment
triplet joins its two leaves. Inside one side, three distinct attachments
form a caterpillar and contribute one triplet. -/
def rawCount (c : Multiplicities) : List Side → ℕ
  | [] => 0
  | x :: xs =>
      choose3 x.mass + x.gain + rawCount c xs +
      x.innerPairs * massTotal xs +
      x.outerPairs * sideSum (fun y => (1 + c.two x.label y.label) * y.mass) xs +
      x.mass * sideSum (fun y => y.innerPairs +
        (1 + c.two y.label x.label) * y.outerPairs) xs +
      x.mass * sidePairs (fun y z =>
        (1 + c.three x.label y.label z.label) * y.mass * z.mass) xs

/-- The excess over one triplet per leaf triple. -/
def extraCount (c : Multiplicities) : List Side → ℕ
  | [] => 0
  | x :: xs => x.gain + extraCount c xs +
      x.outerPairs * sideSum (fun y => c.two x.label y.label * y.mass) xs +
      x.mass * sideSum (fun y => c.two y.label x.label * y.outerPairs) xs +
      x.mass * sidePairs (fun y z =>
        c.three x.label y.label z.label * y.mass * z.mass) xs

def rowTerm (c : Multiplicities) (xs : List Side) : ℕ :=
  sideSum (fun x => x.outerPairs *
    sideSum (fun y => c.two x.label y.label * y.mass) xs) xs

def thirdExtra (c : Multiplicities) : List Side → ℕ
  | [] => 0
  | x :: xs => x.mass * sidePairs (fun y z =>
      c.three x.label y.label z.label * y.mass * z.mass) xs + thirdExtra c xs

/-- All positive compositions, including the empty composition of zero. -/
def compositions : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (List.range (n + 1)).flatMap fun k =>
      (compositions (n - k)).map (fun xs => (k + 1) :: xs)
termination_by n => n
decreasing_by omega

def ValidComposition (n : ℕ) (xs : List ℕ) : Prop :=
  xs.sum = n ∧ ∀ a ∈ xs, 0 < a

/-- Score accumulated by appending the first attachment. -/
def sideScore (E : ℕ → ℕ) (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: xs => E a + sideScore E B xs + B * a * xs.sum

noncomputable def sideDP (E : ℕ → ℕ) (B n : ℕ) : ℕ :=
  (compositions n).toFinset.sup (sideScore E B)

/-- A root recipe records the sizes of its attachment subnetworks and the
extra triplets arising across attachments. It does not identify a recipe
with an arbitrary graph: the graph interpretation is a separately cited
standard generator representation. -/
structure Recipe where
  arity : ℕ
  size : Fin arity → ℕ
  bonus : ℕ

noncomputable instance : DecidableEq Recipe := Classical.decEq _

structure RecipeFamily where
  recipes : ℕ → Finset Recipe
  nonempty : ∀ n, 2 ≤ n → (recipes n).Nonempty
  smaller : ∀ n r, r ∈ recipes n → ∀ i, r.size i < n

def recipeValue (E : ℕ → ℕ) (r : Recipe) : ℕ :=
  r.bonus + ∑ i, E (r.size i)

noncomputable def bellman (F : RecipeFamily) (E : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else (F.recipes n).sup (recipeValue E)

noncomputable def optimum (F : RecipeFamily) (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else
    (F.recipes n).sup (recipeValue (fun a =>
      if h : a < n then optimum F a else 0))
termination_by n
decreasing_by omega

/-- Finite derivations in the represented class. Every child has its own
score; equal-size children need not have equal scores. -/
inductive Derives (F : RecipeFamily) : ℕ → ℕ → Prop
  | base {n : ℕ} (small : n ≤ 1) : Derives F n 0
  | step {n : ℕ} (large : 2 ≤ n) (r : Recipe) (member : r ∈ F.recipes n)
      (values : Fin r.arity → ℕ)
      (children : ∀ i, Derives F (r.size i) (values i)) :
      Derives F n (r.bonus + ∑ i, values i)

/-- The finite table contains all size vectors with total at most N. Each
vector is visited only at its own total, so summing over n does not create
an additional unrestricted factor of N. -/
def boundedVectors (d N : ℕ) : Finset (Fin d → Fin (N + 1)) :=
  Finset.univ.filter (fun v => (∑ i, (v i).val) ≤ N)
def sideTransitions (N : ℕ) :
    Finset (Fin (N + 1) × Fin (2 * N + 1) × Fin (N + 1)) :=
  Finset.univ.filter (fun t => 0 < t.2.2.val ∧ t.2.2.val ≤ t.1.val)


/-- Literal binary graphs used to certify every level-at-most-two coefficient. -/
structure Probe where
  vertices : ℕ
  root : ℕ
  edges : List (ℕ × ℕ)
  groups : List (List ℕ)
  retics : List ℕ
  topo : List ℕ
  edgeSides : ℕ
  deriving DecidableEq

def inDegree (edges : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (edges.filter (fun e => e.2 == v)).length

def outDegree (edges : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (edges.filter (fun e => e.1 == v)).length

def probeShape (p : Probe) : Bool :=
  decide p.edges.Nodup && decide p.groups.flatten.Nodup &&
  decide (p.root < p.vertices) &&
  p.edges.all (fun e => decide (e.1 < p.vertices ∧ e.2 < p.vertices)) &&
  p.groups.flatten.all (fun v => decide (v < p.vertices)) &&
  decide (p.topo.toFinset = Finset.range p.vertices) &&
  (p.topo.length == p.vertices) &&
  p.edges.all (fun e => decide (p.topo.idxOf e.1 < p.topo.idxOf e.2)) &&
  ((List.range p.vertices).filter (fun v => inDegree p.edges v == 2) == p.retics) &&
  decide (p.retics.length ≤ 2) &&
  (List.range p.vertices).all (fun v =>
    if v == p.root then inDegree p.edges v == 0 && outDegree p.edges v == 2
    else if p.groups.flatten.contains v then inDegree p.edges v == 1 && outDegree p.edges v == 0
    else if p.retics.contains v then inDegree p.edges v == 2 && outDegree p.edges v == 1
    else inDegree p.edges v == 1 && outDegree p.edges v == 2)

def selectedEdges (p : Probe) (bits : ℕ) : List (ℕ × ℕ) :=
  p.edges.filter (fun e =>
    if p.retics.contains e.2 then
      e == (p.edges.filter (fun f => f.2 == e.2)).getD
        ((bits / 2 ^ p.retics.idxOf e.2) % 2) (0, 0)
    else true)

def ancestors : ℕ → List (ℕ × ℕ) → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, edges, v => v ::
      match edges.find? (fun e => e.2 == v) with
      | none => []
      | some e => ancestors fuel edges e.1

def probeDisplays (p : Probe) (x y z : ℕ) : Bool :=
  (List.range (2 ^ p.retics.length)).any (fun b =>
    let es := selectedEdges p b
    let ay := ancestors p.vertices es y
    let az := ancestors p.vertices es z
    (ancestors p.vertices es x).any (fun v => ay.contains v && !az.contains v))

def probeTripletCount (p : Probe) (x y z : ℕ) : ℕ :=
  (if probeDisplays p x y z then 1 else 0) +
  (if probeDisplays p x z y then 1 else 0) +
  (if probeDisplays p y z x then 1 else 0)

def probeTwo (p : Probe) (i j : ℕ) : ℕ :=
  if i < p.edgeSides ∧ i ≠ j then
    probeTripletCount p ((p.groups.getD i []).getD 0 0)
      ((p.groups.getD i []).getD 1 0) ((p.groups.getD j []).getD 0 0) - 1
  else 0

def probeTable (p : Probe) : List (List ℕ) × List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range p.groups.length).map (fun i =>
    (List.range p.groups.length).map (fun j => probeTwo p i j)),
   (List.range p.groups.length).flatMap (fun i =>
    (List.range p.groups.length).flatMap (fun j =>
     (List.range p.groups.length).filterMap (fun k =>
       if i < j ∧ j < k then some (i, j, k,
         probeTripletCount p ((p.groups.getD i []).getD 0 0)
          ((p.groups.getD j []).getD 0 0) ((p.groups.getD k []).getD 0 0) - 1)
       else none))))

def probeSwitchings (p : Probe) : Bool :=
  (List.range (2 ^ p.retics.length)).all (fun b =>
    (List.range p.vertices).all (fun v =>
      inDegree (selectedEdges p b) v == (if v == p.root then 0 else 1)))

def probe0 : Probe :=
  ⟨19, 0, [(0, 2), (2, 3), (2, 4), (4, 5), (4, 6), (6, 7), (6, 1), (0, 8), (8, 9), (8, 10), (10, 11), (10, 12), (12, 13), (12, 1), (14, 15), (16, 17), (16, 18), (14, 16), (1, 14)],
    [[3, 5, 7], [9, 11, 13], [15, 17, 18]], [1],
    [0, 2, 8, 3, 4, 9, 10, 5, 6, 11, 12, 7, 13, 1, 14, 15, 16, 17, 18], 2⟩

def probe1 : Probe :=
  ⟨39, 0, [(0, 4), (4, 5), (4, 6), (6, 7), (6, 8), (8, 9), (8, 1), (0, 10), (10, 11), (10, 12), (12, 13), (12, 14), (14, 15), (14, 2), (1, 16), (16, 17), (16, 18), (18, 19), (18, 20), (20, 21), (20, 2), (1, 22), (22, 23), (22, 24), (24, 25), (24, 26), (26, 27), (26, 3), (2, 28), (28, 29), (28, 30), (30, 31), (30, 32), (32, 33), (32, 3), (34, 35), (36, 37), (36, 38), (34, 36), (3, 34)],
    [[5, 7, 9], [11, 13, 15], [17, 19, 21], [23, 25, 27], [29, 31, 33], [35, 37, 38]], [2, 3],
    [0, 4, 10, 5, 6, 11, 12, 7, 8, 13, 14, 9, 1, 15, 16, 22, 17, 18, 23, 24, 19, 20, 25, 26, 21, 2, 27, 28, 29, 30, 31, 32, 33, 3, 34, 35, 36, 37, 38], 5⟩

def probe2 : Probe :=
  ⟨39, 0, [(0, 4), (4, 5), (4, 6), (6, 7), (6, 8), (8, 9), (8, 1), (0, 10), (10, 11), (10, 12), (12, 13), (12, 14), (14, 15), (14, 3), (1, 16), (16, 17), (16, 18), (18, 19), (18, 20), (20, 21), (20, 2), (1, 22), (22, 23), (22, 24), (24, 25), (24, 26), (26, 27), (26, 2), (2, 28), (28, 29), (28, 30), (30, 31), (30, 32), (32, 33), (32, 3), (34, 35), (36, 37), (36, 38), (34, 36), (3, 34)],
    [[5, 7, 9], [11, 13, 15], [17, 19, 21], [23, 25, 27], [29, 31, 33], [35, 37, 38]], [2, 3],
    [0, 4, 10, 5, 6, 11, 12, 7, 8, 13, 14, 9, 1, 15, 16, 22, 17, 18, 23, 24, 19, 20, 25, 26, 21, 27, 2, 28, 29, 30, 31, 32, 33, 3, 34, 35, 36, 37, 38], 5⟩

def probe3 : Probe :=
  ⟨51, 0, [(0, 5), (5, 6), (5, 7), (7, 8), (7, 9), (9, 10), (9, 1), (0, 11), (11, 12), (11, 13), (13, 14), (13, 15), (15, 16), (15, 2), (1, 17), (17, 18), (17, 19), (19, 20), (19, 21), (21, 22), (21, 3), (1, 23), (23, 24), (23, 25), (25, 26), (25, 27), (27, 28), (27, 4), (2, 29), (29, 30), (29, 31), (31, 32), (31, 33), (33, 34), (33, 3), (2, 35), (35, 36), (35, 37), (37, 38), (37, 39), (39, 40), (39, 4), (41, 42), (43, 44), (43, 45), (41, 43), (3, 41), (46, 47), (48, 49), (48, 50), (46, 48), (4, 46)],
    [[6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [42, 44, 45], [47, 49, 50]], [3, 4],
    [0, 5, 11, 6, 7, 12, 13, 8, 9, 14, 15, 10, 1, 16, 2, 17, 23, 29, 35, 18, 19, 24, 25, 30, 31, 36, 37, 20, 21, 26, 27, 32, 33, 38, 39, 22, 28, 34, 3, 40, 4, 41, 46, 42, 43, 47, 48, 44, 45, 49, 50], 6⟩

def probe4 : Probe :=
  ⟨51, 0, [(0, 5), (5, 6), (5, 7), (7, 8), (7, 9), (9, 10), (9, 1), (0, 11), (11, 12), (11, 13), (13, 14), (13, 15), (15, 16), (15, 3), (1, 17), (17, 18), (17, 19), (19, 20), (19, 21), (21, 22), (21, 2), (1, 23), (23, 24), (23, 25), (25, 26), (25, 27), (27, 28), (27, 4), (2, 29), (29, 30), (29, 31), (31, 32), (31, 33), (33, 34), (33, 3), (2, 35), (35, 36), (35, 37), (37, 38), (37, 39), (39, 40), (39, 4), (41, 42), (43, 44), (43, 45), (41, 43), (3, 41), (46, 47), (48, 49), (48, 50), (46, 48), (4, 46)],
    [[6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [42, 44, 45], [47, 49, 50]], [3, 4],
    [0, 5, 11, 6, 7, 12, 13, 8, 9, 14, 15, 10, 1, 16, 17, 23, 18, 19, 24, 25, 20, 21, 26, 27, 22, 2, 28, 29, 35, 30, 31, 36, 37, 32, 33, 38, 39, 34, 3, 40, 4, 41, 46, 42, 43, 47, 48, 44, 45, 49, 50], 6⟩

def probes : List Probe := [probe0, probe1, probe2, probe3, probe4]

def expectedTables : List (List (List ℕ) × List (ℕ × ℕ × ℕ × ℕ)) :=
  [([[0, 0, 1], [0, 0, 1], [0, 0, 0]], [(0, 1, 2, 1)]), ([[0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0]], [(0, 1, 2, 0), (0, 1, 3, 0), (0, 1, 4, 1), (0, 1, 5, 1), (0, 2, 3, 0), (0, 2, 4, 1), (0, 2, 5, 1), (0, 3, 4, 1), (0, 3, 5, 1), (0, 4, 5, 1), (1, 2, 3, 0), (1, 2, 4, 1), (1, 2, 5, 1), (1, 3, 4, 1), (1, 3, 5, 1), (1, 4, 5, 1), (2, 3, 4, 1), (2, 3, 5, 2), (2, 4, 5, 2), (3, 4, 5, 1)]), ([[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0]], [(0, 1, 2, 0), (0, 1, 3, 0), (0, 1, 4, 0), (0, 1, 5, 1), (0, 2, 3, 0), (0, 2, 4, 0), (0, 2, 5, 1), (0, 3, 4, 0), (0, 3, 5, 1), (0, 4, 5, 1), (1, 2, 3, 0), (1, 2, 4, 0), (1, 2, 5, 1), (1, 3, 4, 0), (1, 3, 5, 1), (1, 4, 5, 1), (2, 3, 4, 1), (2, 3, 5, 2), (2, 4, 5, 1), (3, 4, 5, 1)]), ([[0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]], [(0, 1, 2, 0), (0, 1, 3, 0), (0, 1, 4, 0), (0, 1, 5, 0), (0, 1, 6, 1), (0, 1, 7, 1), (0, 2, 3, 0), (0, 2, 4, 0), (0, 2, 5, 0), (0, 2, 6, 1), (0, 2, 7, 1), (0, 3, 4, 0), (0, 3, 5, 0), (0, 3, 6, 1), (0, 3, 7, 1), (0, 4, 5, 0), (0, 4, 6, 1), (0, 4, 7, 1), (0, 5, 6, 1), (0, 5, 7, 1), (0, 6, 7, 2), (1, 2, 3, 0), (1, 2, 4, 0), (1, 2, 5, 0), (1, 2, 6, 1), (1, 2, 7, 1), (1, 3, 4, 0), (1, 3, 5, 0), (1, 3, 6, 1), (1, 3, 7, 1), (1, 4, 5, 0), (1, 4, 6, 1), (1, 4, 7, 1), (1, 5, 6, 1), (1, 5, 7, 1), (1, 6, 7, 2), (2, 3, 4, 0), (2, 3, 5, 0), (2, 3, 6, 1), (2, 3, 7, 1), (2, 4, 5, 0), (2, 4, 6, 1), (2, 4, 7, 1), (2, 5, 6, 1), (2, 5, 7, 1), (2, 6, 7, 2), (3, 4, 5, 0), (3, 4, 6, 1), (3, 4, 7, 1), (3, 5, 6, 1), (3, 5, 7, 1), (3, 6, 7, 2), (4, 5, 6, 1), (4, 5, 7, 1), (4, 6, 7, 2), (5, 6, 7, 2)]), ([[0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]], [(0, 1, 2, 0), (0, 1, 3, 0), (0, 1, 4, 0), (0, 1, 5, 0), (0, 1, 6, 1), (0, 1, 7, 0), (0, 2, 3, 0), (0, 2, 4, 0), (0, 2, 5, 0), (0, 2, 6, 1), (0, 2, 7, 0), (0, 3, 4, 0), (0, 3, 5, 0), (0, 3, 6, 1), (0, 3, 7, 0), (0, 4, 5, 0), (0, 4, 6, 1), (0, 4, 7, 0), (0, 5, 6, 1), (0, 5, 7, 0), (0, 6, 7, 1), (1, 2, 3, 0), (1, 2, 4, 0), (1, 2, 5, 0), (1, 2, 6, 1), (1, 2, 7, 0), (1, 3, 4, 0), (1, 3, 5, 0), (1, 3, 6, 1), (1, 3, 7, 0), (1, 4, 5, 0), (1, 4, 6, 1), (1, 4, 7, 0), (1, 5, 6, 1), (1, 5, 7, 0), (1, 6, 7, 1), (2, 3, 4, 0), (2, 3, 5, 0), (2, 3, 6, 1), (2, 3, 7, 1), (2, 4, 5, 0), (2, 4, 6, 1), (2, 4, 7, 1), (2, 5, 6, 1), (2, 5, 7, 1), (2, 6, 7, 2), (3, 4, 5, 0), (3, 4, 6, 1), (3, 4, 7, 1), (3, 5, 6, 1), (3, 5, 7, 1), (3, 6, 7, 1), (4, 5, 6, 1), (4, 5, 7, 1), (4, 6, 7, 1), (5, 6, 7, 1)])]

-- END SHARED DEFINITIONS

end FullTripletDP

namespace FullTripletDPChallenge

open FullTripletDP

theorem choose2_add (m n : ℕ) :
    choose2 (m + n) = choose2 m + choose2 n + m * n := by
  sorry

theorem choose3_add (m n : ℕ) :
    choose3 (m + n) = choose3 m + choose3 n + choose2 m * n + m * choose2 n := by
  sorry

theorem pairs_partition (xs : List ℕ) :
    choose2 xs.sum = (xs.map choose2).sum + pairMass xs := by
  sorry

theorem compositional_count (c : Multiplicities) (xs : List Side) :
    rawCount c xs = choose3 (massTotal xs) + extraCount c xs := by
  sorry

theorem sides_separate (c : Multiplicities) (diagonal : ∀ a, c.two a a = 0)
    (xs : List Side) :
    extraCount c xs = sideSum Side.gain xs + rowTerm c xs + thirdExtra c xs := by
  sorry

theorem side_score_moment (E : ℕ → ℕ) (B : ℕ) (xs : List ℕ) :
    sideScore E B xs = (xs.map E).sum + B * pairMass xs := by
  sorry

theorem compositions_exact (n : ℕ) (xs : List ℕ) :
    xs ∈ compositions n ↔ ValidComposition n xs := by
  sorry

theorem side_dp_upper (E : ℕ → ℕ) (B n : ℕ) (xs : List ℕ)
    (valid : ValidComposition n xs) : sideScore E B xs ≤ sideDP E B n := by
  sorry

theorem side_dp_attains (E : ℕ → ℕ) (B n : ℕ) :
    ∃ xs, ValidComposition n xs ∧ sideDP E B n = sideScore E B xs := by
  sorry

theorem side_dp_zero (E : ℕ → ℕ) (B : ℕ) : sideDP E B 0 = 0 := by
  sorry

theorem side_dp_recurrence (E : ℕ → ℕ) (B n : ℕ) :
    sideDP E B (n + 1) = (Finset.range (n + 1)).sup
      (fun k => E (k + 1) + sideDP E B (n - k) + B * (k + 1) * (n - k)) := by
  sorry

theorem independent_sides (d : ℕ) (E : ℕ → ℕ) (S B : Fin d → ℕ) (K : ℕ) :
    (∀ xs : Fin d → List ℕ, (∀ i, ValidComposition (S i) (xs i)) →
      K + ∑ i, sideScore E (B i) (xs i) ≤ K + ∑ i, sideDP E (B i) (S i)) ∧
    ∃ xs : Fin d → List ℕ, (∀ i, ValidComposition (S i) (xs i)) ∧
      K + ∑ i, sideScore E (B i) (xs i) = K + ∑ i, sideDP E (B i) (S i) := by
  sorry

theorem side_order_invariant (E : ℕ → ℕ) (B : ℕ) (xs ys : List ℕ)
    (perm : xs.Perm ys) : sideScore E B xs = sideScore E B ys := by
  sorry

theorem optimum_bellman (F : RecipeFamily) (n : ℕ) :
    optimum F n = bellman F (optimum F) n := by
  sorry

theorem representation_optimum (F : RecipeFamily) (n : ℕ) :
    Derives F n (optimum F n) ∧ ∀ g, Derives F n g → g ≤ optimum F n := by
  sorry

theorem side_children_smaller (n S : ℕ) (xs : List ℕ)
    (valid : ValidComposition S xs) (small : S < n) :
    ∀ a ∈ xs, 0 < a ∧ a < n := by
  sorry

theorem side_coefficient_bound (d n : ℕ) (S δ : Fin d → ℕ)
    (total : (∑ i, S i) ≤ n) (bounds : ∀ i, δ i ≤ 2) :
    (∑ i, δ i * S i) ≤ 2 * n := by
  sorry

theorem generator_side_bound (m k s e : ℕ)
    (sinks : s ≤ k)
    (balance : 2 + 2 * m + (k - s) = m + 2 * k)
    (edges : e = 2 + 2 * m + (k - s)) :
    e + s + 2 ≤ 5 * k := by
  sorry

theorem vector_count_bound (d N : ℕ) :
    (boundedVectors d N).card ≤ (N + 1) ^ d := by
  sorry

theorem side_transition_bound (N : ℕ) :
    (sideTransitions N).card ≤ (N + 1) ^ 2 * (2 * N + 1) := by
  sorry

theorem probe_graph_certificate :
    probes.all probeShape = true ∧ probes.all probeSwitchings = true := by
  sorry

theorem coefficient_certificate : probes.map probeTable = expectedTables := by
  sorry

end FullTripletDPChallenge
