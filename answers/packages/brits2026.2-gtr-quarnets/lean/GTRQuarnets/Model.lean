module

public import GTRQuarnets.Profiles

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X Y Ω I J : Type} [Fintype X] [Fintype Ω] {d : ℕ}

abbrev Family (X : Type) := ℝ → X → X → ℝ

/-- A finite mixture of positive path lengths between retained ports. -/
structure Route where
  n : ℕ
  law : Paths (Fin n)

namespace Route

def eval (u : Route) (K : Family X) : X → X → ℝ :=
  fun x y => ∑ s, u.law.weight s * K (u.law.length s) x y

end Route

def terminal (z : Option Route) (K : Family X) : X → X → ℝ :=
  match z with
  | none => K 0
  | some u => u.eval K

def pathProduct (U V : X → X → ℝ) : X → X → ℝ :=
  fun x y => ∑ z, U x z * V z y

def pathMix (w : ℝ) (U V : X → X → ℝ) : X → X → ℝ :=
  fun x y => w * U x y + (1 - w) * V x y

/-- A generator in weighted spectral coordinates. Off-diagonal generator entries
must be nonnegative. -/
def Generator (pi : X → ℝ) (K : Family X) (d : ℕ) : Prop :=
  ∃ (phi : Mode d → X → ℝ) (r : Rates d), stationaryBasis pi phi ∧
    (∀ x y, x ≠ y → 0 ≤ kernel pi phi (fun i => -(r.val i)) x y) ∧
    ∀ t, K t = kernel pi phi (r.edge t).val

namespace F81

def avg (pi f : X → ℝ) : ℝ := ∑ x, pi x * f x

def step (pi : X → ℝ) (s : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  avg pi f + s * (f x - avg pi f)

def kernel [DecidableEq X] (pi : X → ℝ) (s : ℝ) (x y : X) : ℝ :=
  (if x = y then s else 0) + (1 - s) * pi y

/-- Expected product at the leaves of a star with arbitrary downstream messages. -/
def star (pi f g h : X → ℝ) (x y z : ℝ) : ℝ :=
  avg pi (fun a => step pi x f a * step pi y g a * step pi z h a)

/-- The two tree children have the same incoming attenuation u. Each of the two
hybrids chooses one of them independently and uniformly. -/
def theta (pi f g h : X → ℝ) (u t : ℝ) : ℝ :=
  avg pi (fun a => f a * step pi u (fun p => step pi u (fun q =>
    ((step pi t g p + step pi t g q) / 2) * ((step pi t h p + step pi t h q) / 2)) a) a)

/-- The first leaf is hybrid. Its parents are separated by attenuation b,
and both parent-to-hybrid arcs have attenuation v. -/
def triangle (pi f g h : X → ℝ) (b v : ℝ) : ℝ :=
  avg pi (fun p => g p * step pi b (fun q =>
    h q * ((step pi v f p + step pi v f q) / 2)) p)

variable [DecidableEq X]

def family (pi : X → ℝ) : Family X :=
  fun t => kernel pi (Real.exp (-t))

def rates (d : ℕ) : Rates d where
  val i := if i = 0 then 0 else 1
  zero := by simp
  pos i hi := by simp [hi]

def rateMatrix (pi : X → ℝ) (x y : X) : ℝ := pi y - if x = y then 1 else 0

end F81

/-- An observation can take Ω to be the finite type of leaf patterns. -/
structure Population (X Y Ω : Type) where
  weight : Ω → ℝ
  state : Y → Ω → X

namespace Population

variable (S : Population X Y Ω) (phi : Mode d → X → ℝ)

def pair (i : Mode d) (a b : Y) : ℝ :=
  ∑ s, S.weight s * phi i (S.state a s) * phi i (S.state b s)

def tri (a b c : Y) : Trinet d :=
  fun i j k => ∑ s, S.weight s * phi i (S.state a s) * phi j (S.state b s) * phi k (S.state c s)

def four (a b c e : Y) : Quarnet d :=
  fun i j k l => ∑ s, S.weight s * phi i (S.state a s) * phi j (S.state b s) *
    phi k (S.state c s) * phi l (S.state e s)

def detects (pi : X → ℝ) (phi : Mode d → X → ℝ) (a b c : Y) : Prop :=
  ¬ StarTest (productMoment pi phi) (S.tri phi a b c)

def allows (pi : X → ℝ) (phi : Mode d → X → ℝ) (a b c e : Y) : Prop :=
  EdgeTest (S.four phi a b c e) ∧
  (S.detects pi phi a b c ↔ S.detects pi phi a b e) ∧
  (S.detects pi phi c e a ↔ S.detects pi phi c e b)

end Population

def rotate (T : Trinet d) : Trinet d := fun i j k => T k i j

/-- Local trinet model, allowing any order of the three leaves. -/
def TripleModel (C T : Trinet d) (active : Prop) : Prop :=
  ∃ x y z : Arm d, ∃ N : Trinet d, T = scaleThree x y z N ∧
    ((¬ active ∧ N = C) ∨ (active ∧ ∃ p : Triangle d,
      N = p.norm C ∨ N = rotate (p.norm C) ∨ N = rotate (rotate (p.norm C))))

/-- Components incident to an internal vertex of the contracted tree. On a cycle
the pivot lies below the hybrid. The other sectors have a linear backbone order. -/
structure View (Y : Type) where
  same : Y → Y → Prop
  equiv : Equivalence same
  branching : ∃ a b c, ¬ same a b ∧ ¬ same a c ∧ ¬ same b c
  cycle : Prop
  pivot : Y
  ternary : ¬ cycle → ∀ a b c e, ¬ same a b → ¬ same a c → ¬ same b c →
    same a e ∨ same b e ∨ same c e
  rank : Y → ℕ
  labels : ∀ a b, same a b → rank a = rank b
  distinct : ∀ a b, ¬ same a pivot → ¬ same b pivot → ¬ same a b → rank a ≠ rank b

namespace View

variable (v : View Y)

def three (a b c : Y) : Prop := ¬ v.same a b ∧ ¬ v.same a c ∧ ¬ v.same b c

def four (a b c e : Y) : Prop := v.three a b c ∧ ¬ v.same a e ∧ ¬ v.same b e ∧ ¬ v.same c e

def visible (a b c : Y) : Prop :=
  v.cycle ∧ (v.same a v.pivot ∨ v.same b v.pivot ∨ v.same c v.pivot)

def spans (a b c z : Y) : Prop := v.four a b c z ∧ v.cycle ∧ v.same z v.pivot

def ordered (a b c z : Y) : Prop :=
  v.spans a b c z ∧
    ((v.rank a < v.rank b ∧ v.rank b < v.rank c) ∨
     (v.rank c < v.rank b ∧ v.rank b < v.rank a))

def Matches (w : View Y) : Prop :=
  (∀ a b, v.same a b ↔ w.same a b) ∧ (v.cycle ↔ w.cycle) ∧
  (∀ a b c z, v.ordered a b c z ↔ w.ordered a b c z)

def oppositeOnCycle (v : View Y) (x y : Y) : Prop :=
  ∃ a b c z, v.ordered a b c z ∧
    ((v.same x a ∧ v.same y c) ∨ (v.same y a ∧ v.same x c) ∨
     (v.same x b ∧ v.same y z) ∨ (v.same y b ∧ v.same x z))

/-- Adjacent sectors on a cycle are exactly those never opposite in a retained four-cycle. -/
def adjacent (v : View Y) (x y : Y) : Prop :=
  v.cycle ∧ ¬v.same x y ∧ ¬v.oppositeOnCycle x y

/-- Only reticulations on cycles of length at least four are marked. -/
def directed (v : View Y) (x y : Y) : Prop :=
  v.adjacent x y ∧ ∃ a b c, v.ordered a b c y

end View

/-- Internal views of a reduced tree of blobs. For different sites the two
sectors facing each other cover every leaf. Non-singleton sectors lead to a site
with the opposite side of the same edge. -/
structure Skeleton (Y I : Type) where
  view : I → View Y
  internal : Nonempty I
  faces : ∀ i j, i ≠ j → ∃ x y, ∀ z, (view i).same x z ∨ (view j).same y z
  step : ∀ i x y, x ≠ y → (view i).same x y →
    ∃ j u, ∀ z, (view i).same x z ↔ ¬ (view j).same u z

namespace Skeleton

/-- External incidence of an expanded port, including singleton leaf sectors. -/
def leaf (G : Skeleton Y I) (i : I) (x : Y) : Prop :=
  ∀ y, (G.view i).same x y → x = y

def bridge (G : Skeleton Y I) (i j : I) (x y : Y) : Prop :=
  ∀ z, (G.view i).same x z ↔ ¬ (G.view j).same y z

/-- A label-preserving isomorphism of expanded cycle and cut-edge incidences. -/
def Isomorphic (G : Skeleton Y I) (H : Skeleton Y J) : Prop :=
  ∃ f : I ≃ J,
    (∀ i x y, (G.view i).same x y ↔ (H.view (f i)).same x y) ∧
    (∀ i, (G.view i).cycle ↔ (H.view (f i)).cycle) ∧
    (∀ i x, G.leaf i x ↔ H.leaf (f i) x) ∧
    (∀ i j x y, G.bridge i j x y ↔ H.bridge (f i) (f j) x y) ∧
    (∀ i x y, (G.view i).adjacent x y ↔ (H.view (f i)).adjacent x y) ∧
    (∀ i x y, (G.view i).directed x y ↔ (H.view (f i)).directed x y)

end Skeleton

def spinLaw (P : Law3 X) : Law3 X := fun a b c => P c a b

def flipLaw (P : Law3 X) : Law3 X := fun a b c => P b a c

structure Loop where
  backbone : Route
  left : Route
  right : Route
  weight : ℝ
  lo : 0 < weight
  hi : weight < 1

namespace Loop

def law (p : Loop) (pi : X → ℝ) (K : Family X) (U V W : X → X → ℝ) : Law3 X :=
  mix3 p.weight
    (starLaw pi U (pathProduct V (p.backbone.eval K)) (pathProduct W (p.left.eval K)))
    (starLaw pi (pathProduct U (p.backbone.eval K)) V (pathProduct W (p.right.eval K)))

end Loop

inductive Junction
  | fork
  | child (p : Loop)
  | parent (p : Loop) (late : Bool)

namespace Junction

def incoming : Junction → Bool
  | child _ => true
  | _ => false

def active : Junction → Prop
  | fork => False
  | _ => True

def law (pi : X → ℝ) (K : Family X) (u v : Route) (t : Option Route) : Junction → Law3 X
  | fork => starLaw pi (u.eval K) (v.eval K) (terminal t K)
  | child p => p.law pi K (u.eval K) (v.eval K) (terminal t K)
  | parent p true => spinLaw (p.law pi K (terminal t K) (u.eval K) (v.eval K))
  | parent p false => flipLaw (spinLaw (p.law pi K (terminal t K) (v.eval K) (u.eval K)))

end Junction

namespace Population

variable (S : Population X Y Ω)

def marginal (a : Y) (pi : X → ℝ) : Prop :=
  ∀ f : X → ℝ, ∑ s, S.weight s * f (S.state a s) = ∑ x, pi x * f x

def fromPair (pi : X → ℝ) (a b : Y) (U : X → X → ℝ) : Prop :=
  ∀ f g : X → ℝ, ∑ s, S.weight s * f (S.state a s) * g (S.state b s) =
    ∑ x, pi x * f x * act U g x

def fromTri (a b c : Y) (P : Law3 X) : Prop :=
  ∀ f g h : X → ℝ, ∑ s, S.weight s * f (S.state a s) * g (S.state b s) * h (S.state c s) =
    ∑ x, ∑ y, ∑ z, P x y z * f x * g y * h z

def fromFour (a b c e : Y) (P : Law4 X) : Prop :=
  ∀ f g h j : X → ℝ, ∑ s, S.weight s * f (S.state a s) * g (S.state b s) *
    h (S.state c s) * j (S.state e s) =
    ∑ w, ∑ x, ∑ y, ∑ z, P w x y z * f w * g x * h y * j z

def prunedThree (S : Population X Y Ω) (pi : X → ℝ) (K : Family X)
    (a b c : Y) (visible : Prop) : Prop :=
  ∃ (u v z : Route) (j : Junction), (visible ↔ j.active) ∧
    S.fromTri a b c (j.law pi K u v (some z))

def prunedFour (S : Population X Y Ω) (pi : X → ℝ) (K : Family X) (a b c e : Y) : Prop :=
  ∃ (u v w z path : Route) (j k : Junction) (L R : Law3 X),
    (j.incoming = false ∨ k.incoming = false) ∧
    portLaw pi L = j.law pi K u v none ∧ portLaw pi R = k.law pi K w z none ∧
    S.fromFour a b c e (bridgeLaw pi (path.eval K) L R)

end Population

/-- Pair laws on the four retained vertices around an occupied cycle. A and B
are the two paths from the hybrid leaf to the ends of the backbone. -/
def Population.prunedCycle (S : Population X Y Ω) (pi : X → ℝ) (K : Family X)
    (u w v z : Y) : Prop :=
  ∃ (x y t b c A B : Route) (s : ℝ), 0 < s ∧ s < 1 ∧
    S.fromPair pi u w (pathProduct (pathProduct (x.eval K) (y.eval K)) (b.eval K)) ∧
    S.fromPair pi w v (pathProduct (pathProduct (y.eval K) (t.eval K)) (c.eval K)) ∧
    S.fromPair pi u v (pathProduct (pathProduct (pathProduct (x.eval K) (t.eval K)) (b.eval K))
      (c.eval K)) ∧
    S.fromPair pi z u (pathProduct (x.eval K) (pathMix s (A.eval K)
      (pathProduct (pathProduct (B.eval K) (b.eval K)) (c.eval K)))) ∧
    S.fromPair pi z w (pathProduct (y.eval K) (pathMix s
      (pathProduct (A.eval K) (b.eval K)) (pathProduct (B.eval K) (c.eval K)))) ∧
    S.fromPair pi z v (pathProduct (t.eval K) (pathMix s
      (pathProduct (pathProduct (A.eval K) (b.eval K)) (c.eval K)) (B.eval K)))

/-- Local ordinary-state restrictions, stated without spectral coordinates. -/
def View.generates (V : View Y) (pi : X → ℝ) (K : Family X) (S : Population X Y Ω) : Prop :=
  (∀ a b c, V.three a b c → S.prunedThree pi K a b c (V.visible a b c)) ∧
  (∀ a b c e, a ≠ b → c ≠ e → V.same a b → ¬ V.same a c → ¬ V.same a e →
    S.prunedFour pi K a b c e) ∧
  ∀ u w v z, V.spans u w v z → V.rank u < V.rank w → V.rank w < V.rank v →
    S.prunedCycle pi K u w v z

def Skeleton.GTR (G : Skeleton Y I) (S : Population X Y Ω) (d : ℕ) : Prop :=
  ∃ (pi : X → ℝ) (K : Family X), Generator pi K d ∧
    (∀ a, S.marginal a pi) ∧
    (∀ a b, a ≠ b → ∃ u : Route, S.fromPair pi a b (u.eval K)) ∧
    ∀ j, (G.view j).generates pi K S

/-- No assumption on the size of either part is needed. -/
def Population.permitted (S : Population X Y Ω) (pi : X → ℝ) (phi : Mode d → X → ℝ)
    (A : Set Y) : Prop :=
  ∀ a b c e, a ∈ A → b ∈ A → c ∉ A → e ∉ A → a ≠ b → c ≠ e →
    S.allows pi phi a b c e

/-- A sector at the median of a,b,c contains at most one of the three reference taxa. -/
def Population.together (S : Population X Y Ω) (pi : X → ℝ) (phi : Mode d → X → ℝ)
    (a b c x y : Y) : Prop :=
  ∃ A : Set Y, S.permitted pi phi A ∧ x ∈ A ∧ y ∈ A ∧
    ((a ∉ A ∧ b ∉ A) ∨ (a ∉ A ∧ c ∉ A) ∨ (b ∉ A ∧ c ∉ A))


/-- Strict commuting channels indexed by positive real labels, with the
identity at zero. A label can encode a whole path of transitions. -/
structure Channels (d : ℕ) where
  edge : ℝ → Arm d
  empty : ∀ i, (edge 0).val i = 1
  strict : ∀ t, 0 < t → (edge t).strict

/-- Ordinary-state model in which every path has a positive spectrum in
one basis of the stationary function space. -/
def Skeleton.commuting (G : Skeleton Y I) (S : Population X Y Ω) (d : ℕ) : Prop :=
  ∃ (pi : X → ℝ) (K : Family X) (phi : Mode d → X → ℝ) (r : Channels d),
    stationaryBasis pi phi ∧
    (∀ t, K t = kernel pi phi (r.edge t).val) ∧
    (∀ a, S.marginal a pi) ∧
    (∀ a b, a ≠ b → ∃ u : Route, S.fromPair pi a b (u.eval K)) ∧
    ∀ j, (G.view j).generates pi K S

/-- Pair operators of the observed population, including repeated labels. -/
def Population.diagonal (S : Population X Y Ω) (pi : X → ℝ) (phi : Mode d → X → ℝ) : Prop :=
  ∀ a b, S.fromPair pi a b (kernel pi phi (fun i => S.pair phi i a b))

end GTRQuarnets
