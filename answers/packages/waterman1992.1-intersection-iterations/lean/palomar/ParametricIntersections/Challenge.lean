module
public import ParametricIntersections.Defs
public section

namespace ParametricIntersectionsChallenge
open ParametricIntersections Finset
open scoped Classical
theorem contraction (f g : Form) (x : ℚ) (hb : 0 < f.b) (hc : 0 < g.b)
    (pos : 0 < f.eval x) (win : g.eval x ≤ f.eval x) :
    4 * g.potential f.root ≤ f.potential x := by
  sorry

theorem general_bound {s : Set Form} {A B q : ℕ}
    (hsize : ∀ f ∈ s, f.a.natAbs ≤ A ∧ f.b.natAbs ≤ B)
    (run : PositiveRun s q) :
    4 ^ q ≤ A * B ^ 2 * (B + 1) := by
  sorry

theorem integer_run_bound (s : Set Form) (A B q : ℕ)
    (_hA : 1 ≤ A) (_hB : 1 ≤ B) (_hs : s.Finite) (_hzero : Form.mk 0 0 ∈ s)
    (hsize : ∀ f ∈ s, f.a.natAbs ≤ A ∧ f.b.natAbs ≤ B)
    (run : PositiveRun s q) :
    4 ^ q ≤ A * B ^ 2 * (B + 1) := by
  sorry

theorem spaced_run {s : Set Form} {δ D q : ℕ} (h : Spacing s δ D)
    (r : PositiveRun s (q+1)) (far : Far r) : 4^q ≤ D := by
  sorry

theorem local_size {α : Type*} {a b : List α} {f : Counts} (h : f ∈ localCounts a b) :
    sizeBound (1+a.length+b.length) f := by
  sorry

theorem ray_run_bound {α : Type*} (a b : List α) (ref : Counts) (p : ScaledPoint)
    (u : Direction) (q : ℕ)
    (hopt : Optimal (localCounts a b) ref p.point)
    (hp : p.bounded (1 + a.length + b.length))
    (hu : u.bounded (1 + a.length + b.length)) (_hne : u.x ≠ 0 ∨ u.y ≠ 0)
    (run : PositiveRun (rayForms (localCounts a b) ref p u) q) :
    4 ^ q ≤ 480 * (1 + a.length + b.length) ^ 15 := by
  sorry

theorem angle_run_bound {α : Type*} (a b : List α) (ref : Counts) (p : Point)
    (d w : Direction) (q : ℕ)
    (hchart : AngleChart (localCounts a b) ref p d w)
    (hd : d.bounded (1 + a.length + b.length))
    (run : PositiveRun (angleForms (localCounts a b) ref p d w) q) :
    4 ^ q ≤ 24 * (1 + a.length + b.length) ^ 8 := by
  sorry

theorem ray_identity (p : ScaledPoint) (u : Direction) (f ref : Counts) (x : ℚ)
    (hp : 0 < p.denom) :
    (Form.mk ((p.denom:ℤ)*((ref.«matches»:ℤ)-f.«matches») - f.gradientDiff ref p.numer)
      ((p.denom:ℤ) * f.gradientDiff ref u)).eval x =
    p.denom * (f.score (advance p.point u x) - ref.score (advance p.point u x)) := by
  sorry

theorem ray_endpoint {α : Type*} (a b : List α) (ref : Counts) (p : ScaledPoint)
    (u : Direction) (hopt : Optimal (localCounts a b) ref p.point)
    (hp : 0 < p.denom)
    (hex : ∃ f ∈ rayForms (localCounts a b) ref p u, 0 < f.b) :
    ∃ f ∈ rayForms (localCounts a b) ref p u,
      0 < f.b ∧ RayEnd (rayForms (localCounts a b) ref p u) f.root := by
  sorry

theorem ray_without_competitor {α : Type*} (a b : List α) (ref : Counts)
    (p : ScaledPoint) (u : Direction) (hopt : Optimal (localCounts a b) ref p.point)
    (hp : 0 < p.denom)
    (hno : ∀ f ∈ rayForms (localCounts a b) ref p u, f.b ≤ 0) :
    ∀ x : ℚ, 0 ≤ x → ∀ f ∈ rayForms (localCounts a b) ref p u, f.eval x ≤ 0 := by
  sorry

theorem angle_endpoint {α : Type*} (a b : List α) (ref : Counts) (p : Point)
    (d w : Direction) (hchart : AngleChart (localCounts a b) ref p d w) :
    ∃ f ∈ angleForms (localCounts a b) ref p d w,
      0 < f.b ∧ AngleEnd (angleForms (localCounts a b) ref p d w) f.root := by
  sorry

theorem far_ray {α : Type*} {a b : List α} {ref : Counts} {p : ScaledPoint}
    {u : Direction} {k : ℤ} {q : ℕ} (h : Optimal (localCounts a b) ref p.point)
    (hp : 0 < p.denom) (hu : u.bounded (1+a.length+b.length))
    (hk : k.natAbs ≤ 1+a.length+b.length)
    (line : u.y*p.numer.x-u.x*p.numer.y = k*p.denom)
    (r : PositiveRun (rayForms (localCounts a b) ref p u) (q+1)) (far : Far r) :
    4^q ≤ 6*(1+a.length+b.length)^3 := by
  sorry

theorem far_angle {α : Type*} {a b : List α} {ref : Counts} {p : Point}
    {d w : Direction} {q : ℕ} (h : AngleChart (localCounts a b) ref p d w)
    (r : PositiveRun (angleForms (localCounts a b) ref p d w) (q+1)) (far : Far r) :
    4^q ≤ 2*(1+a.length+b.length)^2 := by
  sorry

theorem attained (a b x y : Word) (L s t : ℕ) (W : Word) (p : Point) (ht : t ≤ L) (hy : 0 ≤ p.y) :
    ∃ c ∈ localCounts (a ++ blockX L s t W ++ b) (x ++ blockY L s W ++ y),
      c.score p = blockValue p (L+W.length) s t := by
  sorry

theorem block_upper {α : Type*} {a b : List α} {c : Counts} (h : TraceCounts a b c)
    (p : Point) (hx : 0 ≤ p.x) (hy : 0 ≤ p.y) (r s t u v : ℕ)
    (ha : a.length = s+t+u) (hb : b.length = s+v) (hc : c.«matches» = 0)
    (f : Counts) (hm : f.«matches» + v ≤ r)
    (hs : c.mismatches ≤ f.mismatches) (hi : c.indels ≤ f.indels) :
    f.score p ≤ blockValue p r s t := by
  sorry

theorem separated (p : Point) (h B : ℕ) (hx : 0 ≤ p.x) (hy : 1 ≤ 2*h*p.y)
    (c : Counts) (hc : c.«matches» ≤ B) (hi : 2*h*B < c.indels) : c.score p < 0 := by
  sorry

theorem sentinel (p : Point) (hx : 0 ≤ p.x) (hy : 0 ≤ p.y)
    (h S R : ℕ) (short : S+h < 2*R*(h+1)) (c : Counts) (hm : c.«matches» ≤ S)
    (hs : (h+1)*c.«matches» ≤ S+h+c.indels) :
    c.score p ≤ max (2*(R:ℚ)) (S - h*((S:ℚ)-1)*p.y) := by
  sorry

theorem wrong_code (L R j k : ℕ) (hj : j ≤ R) (hk : k ≤ R)
    (small : L < R+max j k-min j k)
    (a b c : ℕ) (left : a ≤ L) (mid : b ≤ min j k) (right : c ≤ min (R-j) (R-k)) :
    a+b+c < 2*R := by
  sorry

theorem midpoint {h l : ℤ} (big : 2 ≤ h)
    (win : ∀ j : ℤ, 0 ≤ j → j ≤ h → tilt h j ≤ tilt h l) :
    0 < tilt h l ∧ 1 ≤ l ∧ l < h ∧ h-1 ≤ 2*l ∧ 2*l ≤ h+1 := by
  sorry

theorem halving_length {h : ℤ} {q : ℕ} (run : Halves h q) :
    h+1 ≤ 2^(q+1) := by
  sorry

theorem strip_trial (K R i h l : ℤ) (hk : 0 < K) :
    let p := stripPoint K i h
    strip K R (i+l) 1 p - strip K R i 1 p = (tilt h l : ℚ) ∧
    strip K R (i+l) 1 p - strip K R (i+l) 0 p = (l:ℚ) := by
  sorry

theorem strip_back (h l : ℤ) (hh : 1 ≤ h) (hl : l < 0) :
    tilt h l - l < 0 := by
  sorry

theorem fan_trial (i h l : ℤ) :
    let v : Direction := ⟨-2*i+h,1⟩
    fan (i-l) v - fan i v = tilt h l ∧ (-2*i-1)*v.y - v.x = -(h+1) := by
  sorry

theorem fan_start (K i j : ℤ) (hi : K ≤ 2*i) (hj : 0 < j) (hj' : j ≤ K) :
    fan j ⟨2*i+1,-1⟩ < fan 0 ⟨2*i+1,-1⟩ := by
  sorry

theorem cost_sum {I : Type*} (allCalls heavy : Finset I) (sub : heavy ⊆ allCalls)
    (time : I → ℕ) (start : I → ℤ) (q : ℕ)
    (large : ∀ i ∈ heavy, (2:ℤ)^q ≤ start i)
    (runs : ∀ i ∈ heavy, Halves (start i) (time i)) :
    heavy.card * q ≤ ∑ i ∈ allCalls, time i := by
  sorry

theorem inward (h j : ℤ) :
    tilt h j ≤ tilt h (h / 2) ∧ (tilt h j = tilt h (h / 2) → h / 2 ≤ j) := by
  sorry

theorem exact_run (h : ℕ) (hp : 0 < h) : Halves h (Nat.log 2 h) := by
  sorry

theorem far_queries {s : Set Form} {δ D q : ℕ} (h : Spacing s δ D)
    (r : PositiveRun s q) (start : Far r) :
    q + 3 ≤ 4 + Nat.log 4 D := by
  sorry

end ParametricIntersectionsChallenge
