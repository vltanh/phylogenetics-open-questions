module

public import Mathlib

@[expose] public noncomputable section

namespace NNISPRGap

open scoped Classical

abbrev Leaf := Fin 5
abbrev Cherry := Finset Leaf
abbrev Core := Finset Cherry

def validCore (T : Core) : Prop :=
  T.card = 2 ∧ (∀ c ∈ T, c.card = 2) ∧
    ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint a b

def trap : Core := {{0, 4}, {1, 2}}
def mode : Core := {{0, 3}, {1, 4}}
def bridge : Core := {{0, 2}, {1, 4}}

def cherryWeight (c : Cherry) : ℕ :=
  if c = {1, 2} then 1 else if c = {0, 4} then 2 else
    if c = {1, 4} then 3 else if c = {0, 3} then 1 else 0

def coreScore (T : Core) : ℕ := 14 - ∑ c ∈ T, cherryWeight c

def coreNNI (T U : Core) : Prop := T ≠ U ∧ (T ∩ U).Nonempty

def quartetSplit (T : Core) (i : Leaf) : Finset (Finset Cherry) :=
  (T.filter fun c => i ∉ c).image
    fun c => {c, (Finset.univ.erase i) \ c}

def leafSPR (T U : Core) : Prop :=
  T ≠ U ∧ ∃ i : Leaf, quartetSplit T i = quartetSplit U i

abbrev Distribution (Ω : Type) := Ω → ℝ
abbrev Kernel (Ω : Type) := Ω → Ω → ℝ

def pmf {Ω : Type} [Fintype Ω] (w : Distribution Ω) : Prop :=
  (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1

def stochastic {Ω : Type} [Fintype Ω] (P : Kernel Ω) : Prop :=
  ∀ x, pmf (P x)

def stationary {Ω : Type} [Fintype Ω] (P : Kernel Ω) (π : Distribution Ω) : Prop :=
  ∀ y, ∑ x, π x * P x y = π y

def tv {Ω : Type} [Fintype Ω] (p q : Distribution Ω) : ℝ :=
  (∑ x, |p x - q x|) / 2

def advance {Ω : Type} [Fintype Ω] (P : Kernel Ω) (p : Distribution Ω) :
    Distribution Ω :=
  fun y => ∑ x, p x * P x y

def run {Ω : Type} [Fintype Ω] [DecidableEq Ω] (P : Kernel Ω) (x : Ω) :
    ℕ → Distribution Ω
  | 0 => fun y => if x = y then 1 else 0
  | t + 1 => advance P (run P x t)

def normalized {Ω : Type} [Fintype Ω] (w : Distribution Ω) : Distribution Ω :=
  fun x => w x / ∑ y, w y

def potential {Ω : Type} (w : Distribution Ω) (z x : Ω) : ℝ :=
  Real.log (w z) - Real.log (w x)

def mass {Ω : Type} (w : Distribution Ω) (B : Finset Ω) (x : Ω) : ℝ := by
  classical
  exact if x ∈ B then w x / ∑ y ∈ B, w y else 0

def blocks {Ω : Type} [Fintype Ω] (n : ℕ) (k : Finset Ω → ℝ) : Prop :=
  (∀ B, 0 ≤ k B) ∧ (∀ x : Ω, ∑ B : Finset Ω, (if x ∈ B then k B else 0) = 1) ∧
    ∀ B, 0 < k B → 1 / (4 * (n:ℝ)) ≤ k B ∧ B.card ≤ 2*n

def heat {Ω : Type} [Fintype Ω] (w : Distribution Ω) (k : Finset Ω → ℝ) : Kernel Ω :=
  fun x y => ∑ B : Finset Ω, if x ∈ B then k B * mass w B y else 0

def improves {Ω : Type} (w : Distribution Ω) (z : Ω) (k : Finset Ω → ℝ) (g : ℝ) : Prop :=
  ∀ x, x ≠ z → ∃ B, x ∈ B ∧ 0 < k B ∧ ∃ y ∈ B, Real.log (w x) + g ≤ Real.log (w y)

def drift {Ω : Type} [Fintype Ω] [DecidableEq Ω] (P : Kernel Ω) (V : Ω → ℝ)
    (z : Ω) (a h : ℝ) : Prop :=
  ∀ x, ∑ y, P x y * V y ≤ V x + a - (if x = z then 0 else h)

end NNISPRGap

namespace NNISPRGap

open MeasureTheory

open scoped Classical

abbrev Letter := Fin 2 × Fin 2

def change (a : ℝ) (c : Letter) : ℝ := if c = 0 then 1-a else a/3

def legal {E : Type} (a : E → ℝ) : Prop := ∀ e, a e ∈ Set.Icc 0 (3/4 : ℝ)

abbrev Report (E X : Type) := (E → Letter) → X

def word {E I : Type} [Fintype E] (s : E → I → Bool) : Report E (I → Letter) :=
  fun z i => ∑ e, if s e i then z e else 0

def reads {E X : Type} (f : Report E X) : Prop :=
  ∀ (z : E → Letter) (i : E), Function.Injective fun t => f (Function.update z i t)

def massAt {E : Type} [Fintype E] (a : E → ℝ) (z : E → Letter) : ℝ :=
  ∏ e, change (a e) (z e)

def site {E X : Type} [Fintype E] (f : Report E X) (a : E → ℝ) (x : X) : ℝ :=
  ∑ z, if f z = x then massAt a z else 0

def flips {E : Type} [Fintype E] (z : E → Letter) : Finset E :=
  Finset.univ.filter fun e => z e ≠ 0

def total {E : Type} [Fintype E] (a : E → ℝ) : ℝ := ∑ e, a e


end NNISPRGap

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def likelihood {E X : Type} [Fintype E] {N : ℕ} (f : Report E X) (d : Fin N → X)
    (a : E → ℝ) : ℝ := ∏ j, site f a (d j)

def peak {E X : Type} [Fintype E] {N : ℕ} (f : Report E X) (d : Fin N → X) : ℝ :=
  sSup (likelihood f d '' {a | legal a})

def box {E : Type} (a : E → ℝ) (r : ℝ) : Set (E → ℝ) :=
  Set.Icc (fun e => r * a e) (fun e => r * a e + (1-r) * (3/4))

def floorAt {E : Type} (a : E → ℝ) (δ : ℝ) : E → ℝ := fun e => max (a e) δ

def integrated {E X : Type} [Fintype E] {N : ℕ} (f : Report E X) (d : Fin N → X)
    (μ : Measure (E → ℝ)) : ℝ := ∫ a, likelihood f d a ∂μ


end NNISPRGap

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def uniformJC (E : Type) [Fintype E] : Measure (E → ℝ) :=
  (volume {a : E → ℝ | legal a})⁻¹ • (volume.restrict {a : E → ℝ | legal a})

def fullSupport {E : Type} (μ : Measure (E → ℝ)) : Prop :=
  ∀ l u : E → ℝ, (∀ e, 0 < l e ∧ l e < u e ∧ u e < 3/4) →
    0 < μ.real (Set.Icc l u)

def chance {X : Type} [Fintype X] (p : Distribution X) (A : X → Prop) : ℝ :=
  ∑ x, if A x then p x else 0

def iid {X : Type} (p : Distribution X) (N : ℕ) : Distribution (Fin N → X) :=
  fun d => ∏ j, p (d j)

def tally {X : Type} {N : ℕ} (A : X → Prop) (d : Fin N → X) : ℝ :=
  ∑ j, if A (d j) then (1 : ℝ) else 0


end NNISPRGap

namespace NNISPRGap

open MeasureTheory

open scoped Classical

structure Scale (n : ℕ) where
  s : ℝ
  L : ℝ
  δ : ℝ
  T : ℝ
  H : ℝ
  nodes : 5 ≤ n
  large : 2000 ≤ L
  spos : 0 < s
  dpos : 0 < δ
  ds : δ ≤ s
  st : s ≤ T
  th : 4 * (n:ℝ) * T ≤ H
  small : H ≤ 1/4
  floor : (n:ℝ) * δ ≤ s
  ceiling : 16 * (n:ℝ)^2 * s * L ≤ T
  square : 2 * H^2 ≤ s
  error : 2 * (n:ℝ) * (H + 3 * H^2 / δ) ≤ 1
  low : Real.exp (-2*L) ≤ δ/3
  lower : Real.exp (-L-L/10000) ≤ s/3
  upper : H ≤ Real.exp (-L+L/10000)

def reachable {E X : Type} [Fintype E] (n : ℕ) (f : Report E X) : Prop :=
  ∀ x, ∃ z, f z = x ∧ (flips z).card ≤ n

def isolated {E X : Type} [Fintype E] (f : Report E X) (x : X) (z : E → Letter) : Prop :=
  f z = x ∧ ∀ y, f y = x → (flips y).card < 2 → y = z

def preserved {E X : Type} [Fintype E] (f g : Report E X)
    (a b : E → ℝ) (x : X) : Prop :=
  ∃ i j : E, ∃ z z' : E → Letter, isolated f x z ∧ flips z = {i} ∧
    g z' = x ∧ flips z' = {j} ∧ a i ≤ b j

def cutRealization {E X : Type} [Fintype E] (f g : Report E X)
    (s : ℝ) (b : E → ℝ) (x : X) (k l : ℕ) : Prop :=
  (∀ z, f z = x → k ≤ (flips z).card) ∧
    ∃ z, g z = x ∧ (flips z).card = l ∧ ∀ e ∈ flips z, s ≤ b e


end NNISPRGap

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def merged (p r : ℝ) : ℝ := p+r-4*p*r/3

def zeroOn {E : Type} (B : Finset E) (z : E → Letter) : E → Letter :=
  fun i => if i ∈ B then 0 else z i

def joinAt {E : Type} (i j : E) (z : E → Letter) : E → Letter :=
  Function.update z i (z i + z j)

def suppress {E : Type} (i j : E) (a : E → ℝ) : E → ℝ :=
  Function.update a i (merged (a i) (a j))

def projection {E X : Type} (f g : Report E X) (s : ℝ) (a b : E → ℝ) (x : X) : Prop :=
  ∃ (B : Finset E) (i j : E), i ∉ B ∧ j ∈ B ∧
    (∀ z, f z = x → g (zeroOn B (joinAt i j z)) = x) ∧
    ∀ e ∉ B, b e = suppress i j a e ∨ b e = max (suppress i j a e) s


end NNISPRGap

namespace NNISPRGap

open MeasureTheory

open scoped Classical

structure Classes (X R : Type) where
  o : X
  A : R → X → Prop
  w : R → ℝ
  range : ∀ i, w i ∈ Set.Icc (0:ℝ) (3/2)
  excl : ∀ i, ¬ A i o
  disj : ∀ x i j, A i x → A j x → i = j

def other {X R : Type} (D : Classes X R) (x : X) : Prop :=
  x ≠ D.o ∧ ∀ i, ¬ D.A i x

def good {X R : Type} {n N : ℕ} (D : Classes X R) (q : Scale n) (d : Fin N → X) : Prop :=
  (∀ i, |tally (D.A i) d - N*q.s*D.w i| ≤ N*q.s/10000) ∧
    tally (other D) d ≤ N*q.s/(10000*n)

def regular {E X R : Type} [Fintype E] (n : ℕ) (D : Classes X R) (f : Report E X) : Prop :=
  reads f ∧ reachable n f ∧ isolated f D.o 0

def gap {n : ℕ} (q : Scale n) (N : ℕ) : ℝ := N*q.s*q.L/8

def shortFit {n : ℕ} {E : Type} [Fintype E] (q : Scale n) (a : E → ℝ) : Prop :=
  legal a ∧ (∀ i, q.δ ≤ a i) ∧ total a ≤ q.H


end NNISPRGap

namespace NNISPRGap

open MeasureTheory

open scoped Classical

structure Plan {X R : Type} (D : Classes X R) where
  active : Finset R
  k : R → ℕ
  l : R → ℕ
  size : active.card ≤ 10
  before : ∀ i ∈ active, k i = 1 ∨ k i = 2
  after : ∀ i ∈ active, l i = 1 ∨ l i = 2
  gain : 1/2 ≤ ∑ i ∈ active, ((k i:ℝ)-l i)*D.w i

def credit {X R : Type} {D : Classes X R} (C : Plan D) (i : R) : ℝ :=
  (C.k i:ℝ)-C.l i-1/1000

def charge {X R : Type} {D : Classes X R} {n : ℕ} (C : Plan D) (q : Scale n)
    (x : X) : ℝ :=
  -18*q.s - (if x ≠ D.o then (1:ℝ) else 0)/n -
    3*(n:ℝ)*q.L*(if other D x then 1 else 0) +
    ∑ i ∈ C.active, (if D.A i x then (1:ℝ) else 0)*credit C i*q.L

def realizes {E X R : Type} [Fintype E] {D : Classes X R} {n : ℕ} (C : Plan D)
    (q : Scale n) (f g : Report E X) (a b : E → ℝ) : Prop :=
  shortFit q b ∧ total b ≤ total a + 8*q.s ∧
  (∀ i ∈ C.active, ∀ x, D.A i x → cutRealization f g q.s b x (C.k i) (C.l i)) ∧
    ∀ i ∉ C.active, ∀ x, D.A i x → preserved f g a b x ∨ projection f g q.s a b x

def edit {E X R : Type} [Fintype E] {n : ℕ} (D : Classes X R) (q : Scale n)
    (f g : Report E X) : Prop :=
  ∃ C : Plan D, ∀ a, shortFit q a → (∀ i, a i ≤ q.T) → ∃ b, realizes C q f g a b


end NNISPRGap

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def jump (t : ℝ) : ℝ := 3 * (1 - Real.exp (-4*t/3))/4

structure Component (E : Type) [Fintype E] {X R : Type} (D : Classes X R) where
  f : Report E X
  coeff : E → ℝ
  label : E → R
  range : ∀ e, coeff e ∈ Set.Icc (1:ℝ) 3
  distinct : Function.Injective label
  constant : f 0 = D.o
  single : ∀ z e, flips z = {e} → D.A (label e) (f z)

def intensity {E X R : Type} [Fintype E] {D : Classes X R} (S : Component E D)
    (i : R) : ℝ :=
  if h : ∃ e, S.label e = i then S.coeff h.choose else 0

def edgeLaw {E X R : Type} [Fintype E] {D : Classes X R} (S : Component E D)
    (s : ℝ) (e : E) : ℝ := jump (s*S.coeff e)

def mixture {E X R : Type} [Fintype E] {D : Classes X R} (S U : Component E D)
    (s : ℝ) : Distribution X :=
  fun x => (site S.f (edgeLaw S s) x + site U.f (edgeLaw U s) x)/2

def centered {X R : Type} [Fintype X] {n : ℕ} (D : Classes X R) (q : Scale n)
    (p : Distribution X) : Prop :=
  pmf p ∧ (∀ i, |chance p (D.A i) - q.s*D.w i| ≤ q.s/20000) ∧
    chance p (other D) ≤ q.s/(20000*n)


end NNISPRGap

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def failureBound {n : ℕ} (q : Scale n) (N : ℕ) : ℝ :=
  Real.exp (-((N:ℝ)*q.s)/(20000000000*n))

def abundant {n : ℕ} (q : Scale n) (N : ℕ) : Prop :=
  100000000000*(n:ℝ)^2 ≤ (N:ℝ)*q.s

def singleTail {n : ℕ} (q : Scale n) (N : ℕ) : ℝ :=
  Real.exp (-((N:ℝ)*q.s)/(10000000000*n))


end NNISPRGap

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def covered {n N : ℕ} {E X : Type} [Fintype E] (q : Scale n)
    (f : Report E X) (d : Fin N → X) (w : ℝ) : Prop :=
  Real.exp (-gap q N) * peak f d ≤ w ∧ w ≤ peak f d

def prior {E : Type} (μ : Measure (E → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ a ∂μ, legal a) ∧ fullSupport μ


end NNISPRGap

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def share {Ω : Type} (k : Finset Ω → ℝ) (x y : Ω) : Prop :=
  ∃ B, x ∈ B ∧ 0 < k B ∧ y ∈ B

structure Construction (Ω E X R : Type) [Fintype Ω] [Fintype E] [Fintype R] (n : ℕ) where
  D : Classes X R
  edges : Fintype.card E ≤ 2*n
  classes : Fintype.card R ≤ 2*n
  F : Ω → Report E X
  trees : ∀ x, regular n D (F x)
  lift : Core → Ω
  S : Component E D
  U : Component E D
  left : S.f = F (lift trap)
  right : U.f = F (lift mode)
  labels : ∀ i, D.w i = (intensity S i + intensity U i)/2
  k : Finset Ω → ℝ
  bath : blocks n k
  boundary : Finset Ω
  away : lift trap ∉ boundary
  degree : boundary.card ≤ 2*n
  leaf : ∀ T V, validCore T → validCore V →
    leafSPR T V → share k (lift T) (lift V)
  core : ∀ T V, validCore T → validCore V → coreScore V < coreScore T →
    ∀ q : Scale n, edit D q (F (lift T)) (F (lift V))
  neighbor : ∀ x ∈ boundary,
    (∃ T, validCore T ∧ coreNNI trap T ∧ x = lift T) ∨
      ∀ q : Scale n, edit D q (F x) (F (lift trap))
  repair : ∀ x, (∃ T, validCore T ∧ x = lift T) ∨
    ∃ y, share k x y ∧ ∀ q : Scale n, edit D q (F x) (F y)

def proposal {Ω : Type} [Fintype Ω] (k : Finset Ω → ℝ) : Kernel Ω :=
  heat (fun _ => 1) k

def accept {Ω : Type} (w : Distribution Ω) (x y : Ω) : ℝ :=
  min 1 (w y / w x)

def metropolis {Ω : Type} [Fintype Ω] [DecidableEq Ω] (w : Distribution Ω)
    (Q : Kernel Ω) : Kernel Ω := fun x y =>
  Q x y * accept w x y +
    if y = x then ∑ z, Q x z * (1 - accept w x z) else 0

def separated {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R] [DecidableEq Ω]
    {n : ℕ} (G : Construction Ω E X R n) (w : Distribution Ω) (g : ℝ) : Prop :=
  (∀ x, 0 < w x) ∧ pmf (normalized w) ∧ stochastic (heat w G.k) ∧
  stationary (heat w G.k) (normalized w) ∧
  (∀ x, tv (run (heat w G.k) x (64*256*n^3)) (normalized w) ≤ 1/8) ∧
  stochastic (metropolis w (proposal G.k)) ∧
  stationary (metropolis w (proposal G.k)) (normalized w) ∧
  (∀ x, tv (run (metropolis w (proposal G.k)) x (128*256*n^4)) (normalized w) ≤ 1/8) ∧
  ∀ P : Kernel Ω, stochastic P → stationary P (normalized w) →
    (∀ y, y ≠ G.lift trap → y ∉ G.boundary → P (G.lift trap) y = 0) →
    ∀ t : ℕ, (t:ℝ) ≤ Real.exp (g/2) →
      1/2 ≤ tv (run P (G.lift trap) t) (normalized w)


end NNISPRGap

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def fitting {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [DecidableEq Ω] {n N : ℕ} (G : Construction Ω E X R n) (L : ℝ)
    (μ : Ω → Measure (E → ℝ)) (d : Fin N → X) : Prop :=
  separated G (fun x => peak (G.F x) d) (N*Real.exp (-L)*L/8) ∧
  separated G (fun x => integrated (G.F x) d (μ x)) (N*Real.exp (-L)*L/8)

def failure {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R] [Fintype X]
    [DecidableEq Ω] {n : ℕ} (G : Construction Ω E X R n) (L : ℝ)
    (μ : Ω → Measure (E → ℝ)) (N : ℕ) : ℝ :=
  chance (iid (mixture G.S G.U (Real.exp (-L))) N) (fun d => ¬ fitting G L μ d)


end NNISPRGap

namespace NNISPRGap

open MeasureTheory

abbrev Row := Fin 15
abbrev Branch := Fin 7
abbrev Split := Fin 9
abbrev Tip := Fin 4
abbrev Column := Tip → Bool
abbrev Observed := Tip → Letter

def leftPair : Row → Leaf × Leaf :=
  ![(0, 1), (0, 1), (0, 1), (0, 2), (0, 2),
    (0, 2), (0, 3), (0, 3), (0, 3), (0, 4),
    (0, 4), (0, 4), (1, 2), (1, 3), (1, 4)]

def rightPair : Row → Leaf × Leaf :=
  ![(2, 3), (2, 4), (3, 4), (1, 3), (1, 4),
    (3, 4), (1, 2), (1, 4), (2, 4), (1, 2),
    (1, 3), (2, 3), (3, 4), (2, 4), (2, 3)]

def shape (x : Row) : Core :=
  {{(leftPair x).1, (leftPair x).2}, {(rightPair x).1, (rightPair x).2}}

def indexTree (T : Core) : Row :=
  if h : ∃ x : Row, shape x = T then h.choose else 0

def boundary5 : Finset Row :=
  Finset.univ.filter fun x => shape x ≠ trap ∧ (trap ∩ shape x).Nonempty

def deleteBlock (i : Leaf) (x : Row) : Finset Row :=
  Finset.univ.filter fun y => quartetSplit (shape y) i = quartetSplit (shape x) i

def pairBlock (c : Cherry) : Finset Row :=
  Finset.univ.filter fun y => c ∈ shape y


end NNISPRGap

namespace NNISPRGap

open MeasureTheory

def twig (i : Leaf) : Column := fun j => decide (i = 0 ∨ i.val = j.val + 1)

def unionPair (p : Leaf × Leaf) : Column := fun j => xor (twig p.1 j) (twig p.2 j)

def columns (x : Row) : Branch → Column :=
  ![twig 0, twig 1, twig 2, twig 3, twig 4, unionPair (leftPair x), unionPair (rightPair x)]

def signal : Split → Column :=
  ![twig 0, twig 1, twig 2, twig 3, twig 4, unionPair (1,2), unionPair (0,4),
    unionPair (1,4), unionPair (0,3)]

def halfUnits : Split → ℕ := ![2, 2, 2, 2, 2, 1, 2, 3, 1]

def pattern (v : Column) (t : Letter) : Observed := fun i => if v i then t else 0

def group5 (i : Split) (x : Observed) : Prop := ∃ t, t ≠ 0 ∧ x = pattern (signal i) t

def pulse (e : Branch) (t : Letter) : Branch → Letter :=
  fun i => if i = e then t else 0

def report5 (x : Row) : Report Branch Observed := word (columns x)


end NNISPRGap

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def leafTerm (i : Leaf) (B : Finset Row) : ℝ :=
  if ∃ y, B = deleteBlock i y then 1/7 else 0

def cherryTerm (c : Cherry) (B : Finset Row) : ℝ :=
  if B.Nonempty ∧ B = pairBlock c then 1/14 else 0

def alone (B : Finset Row) : ℝ := if B.card = 1 then 1/7 else 0

def cuts5 (B : Finset Row) : ℝ :=
  (∑ i : Leaf, leafTerm i B) + (∑ c : Cherry, cherryTerm c B) + alone B


end NNISPRGap

namespace NNISPRGap

open MeasureTheory

def cut5 (x : Row) (i : Split) : ℕ :=
  if ∃ e, columns x e = signal i then 1 else 2

def cherryTips : Split → Branch × Branch :=
  ![(0,0), (0,0), (0,0), (0,0), (0,0), (1,2), (0,4), (1,4), (0,3)]


def fiveClasses (D : Classes Observed Split) : Prop :=
  D.o = 0 ∧ D.A = group5 ∧ ∀ i, D.w i = (halfUnits i : ℝ)/2


end NNISPRGap

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def leftLabels : Branch → Split := ![0,1,2,3,4,6,5]
def rightLabels : Branch → Split := ![0,1,2,3,4,8,7]

def leftLengths : Branch → ℝ := ![1,1,1,1,1,2,1]
def rightLengths : Branch → ℝ := ![1,1,1,1,1,1,3]

def specified {D : Classes Observed Split} (S : Component Branch D)
    (x : Row) (labels : Branch → Split) (lengths : Branch → ℝ) : Prop :=
  S.f = report5 x ∧ S.label = labels ∧ S.coeff = lengths

def explicitFive (G : Construction Row Branch Observed Split 5) : Prop :=
  fiveClasses G.D ∧ G.F = report5 ∧ G.lift = indexTree ∧
    specified G.S 9 leftLabels leftLengths ∧ specified G.U 7 rightLabels rightLengths ∧
    G.k = cuts5 ∧ G.boundary = boundary5


end NNISPRGap

open NNISPRGap

namespace NNISPRGapChallenge

open scoped Classical
open MeasureTheory

theorem five_taxa :
    ∃ G : Construction Row Branch Observed Split 5, explicitFive G ∧
    ∀ L : ℝ, 1000000 ≤ L →
      (∀ μ : Row → Measure (Branch → ℝ), (∀ x, prior (μ x)) →
        ∀ᶠ N : ℕ in Filter.atTop, failure G L μ N ≤
          Real.exp (-((N:ℝ)*Real.exp (-L))/(20000000000*5))) ∧
      (∀ N : ℕ, 100000000000*(5:ℝ)^2 ≤ (N:ℝ)*Real.exp (-L) →
        failure G L (fun _ => uniformJC Branch) N ≤
          Real.exp (-((N:ℝ)*Real.exp (-L))/(20000000000*5))) := by
  sorry

theorem fixed_separation {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [Fintype X] [DecidableEq Ω] {n : ℕ} (G : Construction Ω E X R n)
    (hn : 5 ≤ n) {L : ℝ} (hL : 1000000 ≤ L) (hs : (n:ℝ) ≤ Real.exp (L/100000))
    {μ : Ω → Measure (E → ℝ)} (hμ : ∀ x, prior (μ x)) :
    ∀ᶠ N : ℕ in Filter.atTop, failure G L μ N ≤
      Real.exp (-((N:ℝ)*Real.exp (-L))/(20000000000*n)) := by
  sorry

theorem joint_separation {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [Fintype X] [DecidableEq Ω] {n N : ℕ} (G : Construction Ω E X R n)
    (hn : 5 ≤ n) {L : ℝ} (hL : 1000000 ≤ L) (hs : (n:ℝ) ≤ Real.exp (L/100000))
    (hN : 100000000000*(n:ℝ)^2 ≤ (N:ℝ)*Real.exp (-L)) :
    failure G L (fun _ => uniformJC E) N ≤
      Real.exp (-((N:ℝ)*Real.exp (-L))/(20000000000*n)) := by
  sorry

theorem five_leaf_trap :
    validCore trap ∧ validCore mode ∧
    coreScore trap = 11 ∧ coreScore mode = 10 ∧ leafSPR trap mode ∧
    (∀ T, validCore T → T ≠ mode → coreScore mode < coreScore T) ∧
    (∀ U, validCore U → coreNNI trap U → 12 ≤ coreScore U) := by
  sorry

theorem five_leaf_two_step_descent (T : Core) (h : validCore T) (hT : T ≠ mode) :
    (leafSPR T mode ∧ coreScore mode < coreScore T) ∨
      (validCore bridge ∧ leafSPR T bridge ∧ leafSPR bridge mode ∧
        coreScore mode < coreScore bridge ∧ coreScore bridge < coreScore T) := by
  sorry

theorem five_geometry :
    ∃ G : Construction Row Branch Observed Split 5, explicitFive G := by
  sorry

theorem concrete_blocks : blocks 5 cuts5 := by
  sorry

theorem edit_five {D : Classes Observed Split} (hD : fiveClasses D)
    {x y : Row} (h : coreScore (shape y) < coreScore (shape x)) (q : Scale 5) :
    edit D q (report5 x) (report5 y) := by
  sorry

theorem exact_cuts (x y : Row) (i : Split) {u : Observed} (hu : group5 i u) (s : ℝ) :
    cutRealization (report5 x) (report5 y) s (fun _ => s) u (cut5 x i) (cut5 y i) := by
  sorry

theorem local_edits {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    {n : ℕ} (G : Construction Ω E X R n) (q : Scale n) :
    edit G.D q (G.F (G.lift trap)) (G.F (G.lift mode)) ∧
    (∀ x ∈ G.boundary, edit G.D q (G.F x) (G.F (G.lift trap))) ∧
    ∀ x, x ≠ G.lift mode → ∃ y, share G.k x y ∧ edit G.D q (G.F x) (G.F y) := by
  sorry

theorem scale_exists {n : ℕ} (hn : 5 ≤ n) {L : ℝ} (hL : 1000000 ≤ L)
    (h : (n:ℝ) ≤ Real.exp (L/100000)) :
    ∃ q : Scale n, q.s = Real.exp (-L) ∧ q.L = L ∧
      q.δ = Real.exp (-L-L/10000) ∧ q.T = Real.exp (-L+L/20000) ∧
      q.H = Real.exp (-L+L/10000) := by
  sorry

theorem mixture_centered {E X R : Type} [Fintype E] [Fintype X] {D : Classes X R}
    {n : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n) (ht : 100000*(n:ℝ)*q.H^2 ≤ q.s)
    (S U : Component E D) (hw : ∀ i, D.w i = (intensity S i + intensity U i)/2) :
    centered D q (mixture S U q.s) := by
  sorry

theorem good_sample {X R : Type} [Fintype X] [Fintype R] {D : Classes X R} {n N : ℕ}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) (hN : abundant q N)
    {p : Distribution X} (hp : centered D q p) :
    chance (iid p N) (fun d => ¬ good D q d) ≤ failureBound q N := by
  sorry

theorem edge_bound {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} (hf : reads f) (x : X) (i : E) :
    site f a x ≤ 1 - a i := by
  sorry

theorem reconstruction {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} {x : X} {z : E → Letter} (h : f z = x)
    {b : ℝ} (hb : 0 ≤ b) (hz : ∀ e ∈ flips z, b ≤ a e) :
    (b/3) ^ (flips z).card * (1 - total a) ≤ site f a x := by
  sorry

theorem one_change {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} {x : X} {z : E → Letter} {i : E} (hz : flips z = {i})
    (h : ∀ y, f y = x → (flips y).card < 2 → y = z) :
    site f a x ≤ a i/3 + total a ^ 2 := by
  sorry

theorem no_change {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} (h : ∀ y, f y = f 0 → (flips y).card < 2 → y = 0) :
    1 - total a ≤ site f a (f 0) ∧ site f a (f 0) ≤ 1 - total a + 2 * total a ^ 2 := by
  sorry

theorem floored_peak {E X R : Type} [Fintype E] [Fintype R] {n N : ℕ} {D : Classes X R}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) (hm : Fintype.card E ≤ 2*n) (hN : 0 < N)
    {d : Fin N → X} (hd : good D q d) {f : Report E X} (hf : regular n D f) :
    ∃ a : E → ℝ, shortFit q a ∧ (∀ i, a i ≤ q.T) ∧
      Real.exp (-4*(N:ℝ)*q.s) * peak f d ≤ likelihood f d a := by
  sorry

theorem projection_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    (hm : Fintype.card E ≤ 2*n) {f g : Report E X} {x : X} {a b : E → ℝ}
    (ha : legal a) (hb : legal b) (hB : total b ≤ q.H) (h : projection f g q.s a b x) :
    Real.exp (-1/(n:ℝ)) * site f a x ≤ site g b x := by
  sorry

theorem charge_site {E X R : Type} [Fintype E] [Fintype X] {D : Classes X R}
    {n : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n)
    {f g : Report E X} (hf : regular n D f) (hg : regular n D g)
    {C : Plan D} {a b : E → ℝ} (ha : shortFit q a) (hb : realizes C q f g a b) (x : X) :
    Real.exp (charge C q x) * site f a x ≤ site g b x := by
  sorry

theorem edit_profile {E X R : Type} [Fintype E] [Fintype X] [Fintype R] {D : Classes X R}
    {n N : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n) (hr : Fintype.card R ≤ 2*n)
    (hN : 0 < N) {d : Fin N → X} (hd : good D q d)
    {f g : Report E X} (hf : regular n D f) (hg : regular n D g) (he : edit D q f g) :
    Real.exp (2*gap q N) * peak f d ≤ peak g d := by
  sorry

theorem compare_integral {E X : Type} [Fintype E] [Fintype X] {N : ℕ}
    (f : Report E X) (d : Fin N → X) {μ : Measure (E → ℝ)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, legal a) {r v : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ a, legal a → v ≤ μ.real (box a r)) :
    v * r ^ (Fintype.card E * N) * peak f d ≤ integrated f d μ ∧
      integrated f d μ ≤ peak f d := by
  sorry

theorem eventual_integral {E X : Type} [Fintype E] [Fintype X] {n : ℕ} (q : Scale n)
    (hm : Fintype.card E ≤ 2*n) {μ : Measure (E → ℝ)} (hμ : prior μ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (f : Report E X) (d : Fin N → X),
      covered q f d (integrated f d μ) := by
  sorry

theorem uniform_covered {E X : Type} [Fintype E] [Fintype X] {n N : ℕ} (q : Scale n)
    (h : q.s = Real.exp (-q.L)) (hm : Fintype.card E ≤ 2*n) (hN : abundant q N)
    (f : Report E X) (d : Fin N → X) :
    covered q f d (integrated f d (uniformJC E)) := by
  sorry

theorem heat_chain {Ω : Type} [Fintype Ω] {n : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ}
    (hw : ∀ x, 0 < w x) (hk : blocks n k) :
    stochastic (heat w k) ∧ stationary (heat w k) (normalized w) := by
  sorry

theorem slow {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n : ℕ} {w : Distribution Ω}
    {P : Kernel Ω} {u z : Ω} {B : Finset Ω} {g : ℝ}
    (hw : ∀ x, 0 < w x) (hP : stochastic P) (hs : stationary P (normalized w))
    (hu : u ∉ B) (hb : B.card ≤ 2*n)
    (hl : ∀ y, y ≠ u → y ∉ B → P u y = 0)
    (hn : ∀ y ∈ B, Real.log (w y) + g ≤ Real.log (w u))
    (hz : Real.log (w u) + g ≤ Real.log (w z)) (t : ℕ) :
    1 - (2 * (n:ℝ) * t + 1) * Real.exp (-g) ≤ tv (run P u t) (normalized w) := by
  sorry

theorem log_drift {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ} {z : Ω} {g : ℝ}
    (hn : 0 < n) (hw : ∀ x, 0 < w x) (hk : blocks n k) (hg : 0 < g)
    (hi : improves w z k g) :
    (∀ x, 0 ≤ potential w z x) ∧
      drift (heat w k) (potential w z) z (2*n) (g / (4*n)) := by
  sorry

theorem average_mixes {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {P : Kernel Ω} {π : Distribution Ω} {V : Ω → ℝ} {z : Ω} {a h L : ℝ}
    (hP : stochastic P) (hπ : pmf π) (hs : stationary P π)
    (hv : ∀ x, 0 ≤ V x ∧ V x ≤ L) (hh : 0 < h) (hd : drift P V z a h)
    (t : ℕ) (ht : 0 < t) (hc : L + 2*a*t ≤ (t:ℝ)*h/8) (x : Ω) :
    tv (run P x t) π ≤ 1/8 := by
  sorry

theorem fast {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n D : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ} {z : Ω} {g : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hw : ∀ x, 0 < w x)
    (hk : blocks n k) (hg : 256 * (n:ℝ)^2 ≤ g)
    (hi : improves w z k g) (hr : ∀ x, potential w z x ≤ D * (n:ℝ)^2 * g) :
    stochastic (heat w k) ∧ stationary (heat w k) (normalized w) ∧
    ∀ x, tv (run (heat w k) x (64*D*n^3)) (normalized w) ≤ 1/8 := by
  sorry

theorem mixing_separation {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [Fintype X] [DecidableEq Ω] {n N : ℕ}
    (G : Construction Ω E X R n) (q : Scale n) (hN : abundant q N)
    {d : Fin N → X} (hd : good G.D q d) {w : Distribution Ω}
    (hw : ∀ x, covered q (G.F x) d (w x)) :
    separated G w (gap q N) := by
  sorry

theorem uniform_proposal {Ω : Type} [Fintype Ω] {n : ℕ} {k : Finset Ω → ℝ}
    (hn : 0 < n) (hk : blocks n k) :
    stochastic (proposal k) ∧ (∀ x y, proposal k x y = proposal k y x) ∧
    ∀ x y, share k x y → 1/(8*(n:ℝ)^2) ≤ proposal k x y := by
  sorry

theorem metropolis_stationary {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {w : Distribution Ω} {Q : Kernel Ω} (hw : ∀ x, 0 < w x) (hQ : stochastic Q)
    (hs : ∀ x y, Q x y = Q y x) :
    stochastic (metropolis w Q) ∧ stationary (metropolis w Q) (normalized w) := by
  sorry

theorem metropolis_drift {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ} {z : Ω} {g : ℝ}
    (hn : 0 < n) (hw : ∀ x, 0 < w x) (hk : blocks n k) (hg : 0 < g)
    (hi : improves w z k g) :
    drift (metropolis w (proposal k)) (potential w z) z 1 (g/(8*(n:ℝ)^2)) := by
  sorry

theorem metropolis_mixes {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n D : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ} {z : Ω} {g : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hw : ∀ x, 0 < w x)
    (hk : blocks n k) (hg : 256 * (n:ℝ)^2 ≤ g)
    (hi : improves w z k g) (hr : ∀ x, potential w z x ≤ D * (n:ℝ)^2 * g) :
    stochastic (metropolis w (proposal k)) ∧
    stationary (metropolis w (proposal k)) (normalized w) ∧
    ∀ x, tv (run (metropolis w (proposal k)) x (128*D*n^4)) (normalized w) ≤ 1/8 := by
  sorry

end NNISPRGapChallenge
