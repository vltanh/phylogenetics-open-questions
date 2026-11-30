import Mathlib

noncomputable section

/-! The literal finite Fourier parameterization of the rooted diamond in the paper.
No identifiability or graph-reduction hypothesis is built into these definitions. -/
namespace RootBlobImage

@[ext] structure Channel where
  x : ℝ
  y : ℝ
  z : ℝ

def p0 (a : Channel) : ℝ := (1 + a.x + a.y + a.z) / 4
def p1 (a : Channel) : ℝ := (1 + a.x - a.y - a.z) / 4
def p2 (a : Channel) : ℝ := (1 - a.x + a.y - a.z) / 4
def p3 (a : Channel) : ℝ := (1 - a.x - a.y + a.z) / 4

structure Admissible (a : Channel) : Prop where
  x_pos : 0 < a.x
  x_lt : a.x < 1
  y_pos : 0 < a.y
  y_lt : a.y < 1
  z_pos : 0 < a.z
  z_lt : a.z < 1
  p1_nonneg : 0 ≤ p1 a
  p2_nonneg : 0 ≤ p2 a
  p3_nonneg : 0 ≤ p3 a

structure Strict (a : Channel) : Prop where
  adm : Admissible a
  p1_pos : 0 < p1 a
  p2_pos : 0 < p2 a
  p3_pos : 0 < p3 a

def mul (a b : Channel) : Channel := ⟨a.x * b.x, a.y * b.y, a.z * b.z⟩
def blend (w : ℝ) (a b : Channel) : Channel :=
  ⟨w * a.x + (1-w) * b.x, w * a.y + (1-w) * b.y,
    w * a.z + (1-w) * b.z⟩
def jc (t : ℝ) : Channel := ⟨t,t,t⟩
def amplify (a : Channel) (c : ℝ) : Channel := ⟨a.x/c,a.y/c,a.z/c⟩

inductive Family where
  | JC | K2P | K3P
  deriving DecidableEq

def InFamily : Family → Channel → Prop
  | .JC, a => a.x = a.y ∧ a.y = a.z
  | .K2P, a => a.x = a.z
  | .K3P, _ => True

/- The two reticulations choose parent U with probabilities leftWeight and
rightWeight. The other parent is V. outL/outR lead to the cherry vertices. -/
structure Blob where
  rootU : Channel
  rootV : Channel
  uL : Channel
  vL : Channel
  uR : Channel
  vR : Channel
  outL : Channel
  outR : Channel
  leftWeight : ℝ
  rightWeight : ℝ

structure Valid (b : Blob) : Prop where
  rootU_adm : Admissible b.rootU
  rootV_adm : Admissible b.rootV
  uL_adm : Admissible b.uL
  vL_adm : Admissible b.vL
  uR_adm : Admissible b.uR
  vR_adm : Admissible b.vR
  outL_adm : Admissible b.outL
  outR_adm : Admissible b.outR
  left_pos : 0 < b.leftWeight
  left_lt : b.leftWeight < 1
  right_pos : 0 < b.rightWeight
  right_lt : b.rightWeight < 1

def HasFamily (f : Family) (b : Blob) : Prop :=
  InFamily f b.rootU ∧ InFamily f b.rootV ∧
  InFamily f b.uL ∧ InFamily f b.vL ∧
  InFamily f b.uR ∧ InFamily f b.vR ∧
  InFamily f b.outL ∧ InFamily f b.outR

def pathUU (b : Blob) : Channel := mul (mul b.outL b.outR) (mul b.uL b.uR)
def pathUV (b : Blob) : Channel :=
  mul (mul b.outL b.outR) (mul (mul b.uL (mul b.rootU b.rootV)) b.vR)
def pathVU (b : Blob) : Channel :=
  mul (mul b.outL b.outR) (mul (mul b.vL (mul b.rootV b.rootU)) b.uR)
def pathVV (b : Blob) : Channel := mul (mul b.outL b.outR) (mul b.vL b.vR)

def effective (b : Blob) : Channel :=
  blend b.leftWeight (blend b.rightWeight (pathUU b) (pathUV b))
    (blend b.rightWeight (pathVU b) (pathVV b))

def margin (a : Channel) : ℝ :=
  min (1-a.x) (min (1-a.y) (min (1-a.z)
    (min (1+a.x-a.y-a.z) (min (1-a.x+a.y-a.z) (1-a.x-a.y+a.z)))))
def liftTime (a : Channel) : ℝ := 1 - margin a / 8
def contraction (t : ℝ) : ℝ := (t^3 + t^5) / 2
def liftAt (a : Channel) (t : ℝ) : Blob :=
  { rootU := jc t, rootV := jc t, uL := jc t, vL := jc t,
    uR := jc t, vR := jc t, outL := amplify a (contraction t),
    outR := jc t, leftWeight := 1/2, rightWeight := 1/2 }
def lift (a : Channel) : Blob := liftAt a (liftTime a)

inductive State where
  | A | C | G | T
  deriving DecidableEq, Fintype

def xor : State → State → State
  | .A, a => a
  | a, .A => a
  | .C, .C => .A
  | .G, .G => .A
  | .T, .T => .A
  | .C, .G => .T
  | .G, .C => .T
  | .C, .T => .G
  | .T, .C => .G
  | .G, .T => .C
  | .T, .G => .C

def eval (a : Channel) : State → ℝ
  | .A => 1
  | .C => a.x
  | .G => a.y
  | .T => a.z

def quartet (a b c d e : Channel) (i j k l : State) : ℝ :=
  if xor i j = xor k l then
    eval a i * eval b j * eval c k * eval d l * eval e (xor i j)
  else 0

/- An explicit mixture of the four retained-parent trees, before collecting
the internal-edge polynomial. This is the network's defining Fourier map. -/
def network (a b c d : Channel) (n : Blob) (i j k l : State) : ℝ :=
  n.leftWeight *
    (n.rightWeight * quartet a b c d (pathUU n) i j k l +
      (1-n.rightWeight) * quartet a b c d (pathUV n) i j k l) +
  (1-n.leftWeight) *
    (n.rightWeight * quartet a b c d (pathVU n) i j k l +
      (1-n.rightWeight) * quartet a b c d (pathVV n) i j k l)

def boundary : Channel := ⟨3/5,1/5,3/5⟩

end RootBlobImage

namespace RootBlobImage

inductive Vertex where
  | u | v | hL | hR | left | right | a | b | c | d
  deriving DecidableEq

/-- Only undirected candidate edges. Directed reticulation edges are all in the core. -/
inductive RootEdge where
  | uv | hL_left | hR_right | left_a | left_b | right_c | right_d
  deriving DecidableEq

def ends : RootEdge → Vertex × Vertex
  | .uv => (.u,.v)
  | .hL_left => (.hL,.left)
  | .hR_right => (.hR,.right)
  | .left_a => (.left,.a)
  | .left_b => (.left,.b)
  | .right_c => (.right,.c)
  | .right_d => (.right,.d)

/- Directed hybrid edges occur only in their forward direction; the other
edges may be traversed both ways while testing potential root positions. -/
def steps : List (Vertex × Vertex) :=
  [(.u,.v),(.v,.u),(.u,.hL),(.v,.hL),(.u,.hR),(.v,.hR),
   (.hL,.left),(.left,.hL),(.hR,.right),(.right,.hR),
   (.left,.a),(.a,.left),(.left,.b),(.b,.left),
   (.right,.c),(.c,.right),(.right,.d),(.d,.right)]

def Step (a b : Vertex) : Prop := (a,b) ∈ steps
def InCore (v : Vertex) : Prop := v = .u ∨ v = .v

inductive Reach : Vertex → Vertex → Prop
  | refl (a : Vertex) : Reach a a
  | step {a b c : Vertex} : Step a b → Reach b c → Reach a c

def RootReachable (e : RootEdge) : Prop :=
  ∀ v, Reach (ends e).1 v ∨ Reach (ends e).2 v

end RootBlobImage

namespace RootBlobImage

/-- In the K2P convention x=z, nonnegative continuous-time rates are equivalent
to y >= x^2, once the positive eigenvalue requirements are imposed. -/
def squareGap (a : Channel) : ℝ := a.y - a.x ^ 2

def RateCompatible (a : Channel) : Prop := a.x ^ 2 ≤ a.y

def RateInterior (a : Channel) : Prop := a.x ^ 2 < a.y

def ContinuousK2P (a : Channel) : Prop := InFamily .K2P a ∧ RateCompatible a

def RateBlob (b : Blob) : Prop :=
  RateCompatible b.rootU ∧ RateCompatible b.rootV ∧
  RateCompatible b.uL ∧ RateCompatible b.vL ∧
  RateCompatible b.uR ∧ RateCompatible b.vR ∧
  RateCompatible b.outL ∧ RateCompatible b.outR

def ContinuousBlob (b : Blob) : Prop := HasFamily .K2P b ∧ RateBlob b

/-- Strictly positive transition entries, but one continuous-time rate is zero. -/
def continuousBoundary : Channel := ⟨1/2,1/4,1/2⟩

def rateMargin (a : Channel) : ℝ := min (margin a) (1-a.x^2/a.y)
def rateTime (a : Channel) : ℝ := 1-rateMargin a/8
def rateLift (a : Channel) : Blob := liftAt a (rateTime a)

end RootBlobImage

namespace RootBlobImage

/- In the source's semidirected Fourier model the edge UV is one arbitrary
channel. In these coordinates it is represented by rootU * rootV; neither
factor individually is constrained. Every channel is represented by itself
times (1,1,1). This avoids assuming that stochastic boundary channels split. -/
structure SemiValid (b : Blob) : Prop where
  center_adm : Admissible (mul b.rootU b.rootV)
  uL_adm : Admissible b.uL
  vL_adm : Admissible b.vL
  uR_adm : Admissible b.uR
  vR_adm : Admissible b.vR
  outL_adm : Admissible b.outL
  outR_adm : Admissible b.outR
  left_pos : 0 < b.leftWeight
  left_lt : b.leftWeight < 1
  right_pos : 0 < b.rightWeight
  right_lt : b.rightWeight < 1

def SemiFamily (f : Family) (b : Blob) : Prop :=
  InFamily f (mul b.rootU b.rootV) ∧
  InFamily f b.uL ∧ InFamily f b.vL ∧
  InFamily f b.uR ∧ InFamily f b.vR ∧
  InFamily f b.outL ∧ InFamily f b.outR

def SemiRateBlob (b : Blob) : Prop :=
  RateCompatible (mul b.rootU b.rootV) ∧
  RateCompatible b.uL ∧ RateCompatible b.vL ∧
  RateCompatible b.uR ∧ RateCompatible b.vR ∧
  RateCompatible b.outL ∧ RateCompatible b.outR

end RootBlobImage

namespace RootBlobImage

/-! Literal finite mixtures of two-terminal paths. Every path has one common
amplifier and `length i` further edges, all carrying the same JC channel. -/

def pathCoefficient {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (t : ℝ) : ℝ :=
  Finset.univ.sum (fun i => weight i * t ^ length i)

def pathMixture {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (t : ℝ) (b : Channel) : Channel :=
  ⟨Finset.univ.sum (fun i => weight i * (b.x * t ^ length i)),
   Finset.univ.sum (fun i => weight i * (b.y * t ^ length i)),
   Finset.univ.sum (fun i => weight i * (b.z * t ^ length i))⟩

def pathTime (a : Channel) (bound : ℕ) : ℝ :=
  1 - margin a / (2 * ((bound : ℝ) + 1))

def pathAmplifier {ι : Type*} [Fintype ι] (a : Channel)
    (weight : ι → ℝ) (length : ι → ℕ) (bound : ℕ) : Channel :=
  amplify a (pathCoefficient weight length (pathTime a bound))

end RootBlobImage

namespace RootBlobImageChallenge
open RootBlobImage

theorem root_reachability_iff (e : RootEdge) : RootReachable e ↔ e = .uv := by
  sorry

theorem kernel_sum (a : Channel) : p0 a + p1 a + p2 a + p3 a = 1 := by
  sorry

theorem mul_strict {a b : Channel} (ha : Admissible a) (hb : Admissible b) :
    Strict (mul a b) := by
  sorry

theorem semi_effective_strict {b : Blob} (h : SemiValid b) : Strict (effective b) := by
  sorry

theorem lift_valid {a : Channel} (h : Strict a) : Valid (lift a) := by
  sorry

theorem lift_effective {a : Channel} (h : Strict a) : effective (lift a) = a := by
  sorry

theorem semi_effective_image_iff (f : Family) {a : Channel} (hf : InFamily f a) :
    (∃ b : Blob, SemiValid b ∧ SemiFamily f b ∧ effective b = a) ↔ Strict a := by
  sorry

theorem network_reduction (a b c d : Channel) (n : Blob) (i j k l : State) :
    network a b c d n i j k l = quartet a b c d (effective n) i j k l := by
  sorry

theorem scalar_ratio (a b c d e : ℝ) :
    (a*c*e)*(b*d*e) = (a*b)*(c*d)*e^2 := by
  sorry

theorem internal_unique
    {a b c d e A B C D E : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hE : Admissible E)
    (h : ∀ i j k l, quartet a b c d e i j k l = quartet A B C D E i j k l) : e = E := by
  sorry

theorem semi_quartet_image_iff (f : Family)
    {a b c d e : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hf : InFamily f e) :
    (∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧ SemiFamily f n ∧
      (∀ i j k l, quartet a b c d e i j k l = network A B C D n i j k l)) ↔
      Strict e := by
  sorry

theorem boundary_admissible : Admissible boundary := by
  sorry

theorem boundary_not_product :
    ¬ ∃ a b : Channel, Admissible a ∧ Admissible b ∧ mul a b = boundary := by
  sorry

theorem semi_boundary_not_network
    {a b c d : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d) :
    ¬ ∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧
      (∀ i j k l, quartet a b c d boundary i j k l = network A B C D n i j k l) := by
  sorry

theorem jc_all_realized {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ b : Blob, Valid b ∧ HasFamily .JC b ∧ effective b = jc t := by
  sorry

theorem semi_effective_rate_strict (b : Blob) (hv : SemiValid b)
    (hc : SemiRateBlob b) : RateInterior (effective b) := by
  sorry

theorem continuous_boundary_strict : Strict continuousBoundary := by
  sorry

theorem continuous_boundary_valid : ContinuousK2P continuousBoundary := by
  sorry

theorem rateLift_valid {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) (hr : RateInterior a) : Valid (rateLift a) := by
  sorry

theorem rateLift_compatible {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) (hr : RateInterior a) : RateBlob (rateLift a) := by
  sorry

theorem rateLift_effective {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) (hr : RateInterior a) : effective (rateLift a) = a := by
  sorry

theorem semi_continuous_image_iff {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) :
    (∃ b : Blob, SemiValid b ∧ SemiFamily .K2P b ∧ SemiRateBlob b ∧ effective b = a) ↔
      RateInterior a := by
  sorry

theorem semi_continuous_quartet_image_iff
    {a b c d e : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hf : InFamily .K2P e) :
    (∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧ SemiFamily .K2P n ∧ SemiRateBlob n ∧
      (∀ i j k l, quartet a b c d e i j k l = network A B C D n i j k l)) ↔
      RateInterior e := by
  sorry

theorem semi_continuous_boundary_not_network
    {a b c d : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d) :
    ¬ ∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧ SemiRateBlob n ∧
      (∀ i j k l,
        quartet a b c d continuousBoundary i j k l = network A B C D n i j k l) := by
  sorry

theorem center_is_arbitrary (e : Channel) : mul e ⟨1,1,1⟩ = e := by
  sorry

theorem network_depends_only_on_center (a b c d : Channel) (n : Blob)
    (rU rV : Channel) (h : mul rU rV = mul n.rootU n.rootV)
    (i j k l : State) :
    network a b c d {n with rootU := rU, rootV := rV} i j k l =
      network a b c d n i j k l := by
  sorry

theorem path_coefficient_gap {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (bound : ℕ)
    (hw : ∀ i, 0 ≤ weight i) (hs : Finset.univ.sum weight = 1)
    (hbound : ∀ i, length i ≤ bound) {a : Channel} (ha : Strict a) :
    0 < pathCoefficient weight length (pathTime a bound) ∧
    1 - margin a < pathCoefficient weight length (pathTime a bound) := by
  sorry

theorem path_mixture_factor {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (t : ℝ) (b : Channel) :
    pathMixture weight length t b = mul b (jc (pathCoefficient weight length t)) := by
  sorry

theorem path_lift {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (bound : ℕ)
    (hw : ∀ i, 0 < weight i) (hs : Finset.univ.sum weight = 1)
    (hlen : ∀ i, 1 ≤ length i) (hbound : ∀ i, length i ≤ bound)
    {a : Channel} (ha : Strict a) (f : Family) (hf : InFamily f a) :
    0 < pathTime a bound ∧ pathTime a bound < 1 ∧
    Strict (pathAmplifier a weight length bound) ∧
    InFamily f (pathAmplifier a weight length bound) ∧
    (∀ i, Strict (jc (pathTime a bound ^ length i))) ∧
    pathMixture weight length (pathTime a bound)
      (pathAmplifier a weight length bound) = a := by
  sorry

theorem jc_path_lift {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (bound : ℕ)
    (hw : ∀ i, 0 < weight i) (hs : Finset.univ.sum weight = 1)
    (hlen : ∀ i, 1 ≤ length i) (hbound : ∀ i, length i ≤ bound)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < pathTime (jc q) bound ∧ pathTime (jc q) bound < 1 ∧
    Strict (pathAmplifier (jc q) weight length bound) ∧
    InFamily .JC (pathAmplifier (jc q) weight length bound) ∧
    (∀ i, Strict (jc (pathTime (jc q) bound ^ length i))) ∧
    pathMixture weight length (pathTime (jc q) bound)
      (pathAmplifier (jc q) weight length bound) = jc q := by
  sorry

end RootBlobImageChallenge
