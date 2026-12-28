module
public import GridSampling.Bounds
public noncomputable section

namespace GridSamplingChallenge
open GridSampling
open scoped BigOperators

theorem strict_grid (a b c x y h : ℤ) (hh : 0 < h) :
    (a:ℝ)*((x:ℝ)/h)+(b:ℝ)*((y:ℝ)/h)<c ↔ a*x+b*y ≤ h*c-1 :=
  GridSampling.strict_grid a b c x y h hh

theorem marker_index (U i j : ℕ) (forward : i*(U+1) ≤ j*(U+1)+U)
    (backward : j*(U+1) ≤ i*(U+1)+U) : i=j :=
  GridSampling.marker_index U i j forward backward

theorem delimiter_length (U : ℕ) : (delimiter U).length=(U+1)^2 :=
  GridSampling.delimiter_length U

theorem alternating_length (j : ℕ) (side : Bool) : (word j side).length=2*j+1 :=
  GridSampling.alternating_length j side

theorem synchronized_envelope (levels : List ℕ) (pos : ∀ j ∈ levels, 0<j)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (free : Bool) :
    Optimum levels x y free (envelope levels x y) :=
  GridSampling.synchronized_envelope levels pos x y hx hy free

theorem integral_strip (a b L : ℕ) (ha : 3 ≤ a) (hab : a < b) (hb : b ≤ L) :
    (∃ x y : ℕ, 0<x ∧ x<L ∧ 0<y ∧ y<L ∧ a<x+y ∧ x+y<b) ↔ a+1<b :=
  GridSampling.integral_strip a b L ha hab hb

theorem counts_from_gaps (M : ℕ) (hM : 2 ≤ M) (z : Bits M) :
    let selected := ((List.range (M+1)).filter (fun i => bit z i)).map (·+3)
    let gaps := selected.zip selected.tail
    gaps.length = strips z ∧
      (gaps.filter (fun ab => decide (ab.1+1=ab.2))).length = misses z :=
  GridSampling.counts_from_gaps M hM z

theorem exact_pg_function (M : ℕ) (hM : 2 ≤ M) (p u v : ℝ) :
    (∑ z : Bits M, chance z p * u^(strips z) * v^(misses z)) =
      let s := (transfer p u v)^[M-1] (0,u)
      s.1+v*s.2 :=
  GridSampling.exact_pg_function M hM p u v

theorem first_moments (M : ℕ) (hM : 2 ≤ M) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ z : Bits M, chance z p * strips z) = 1+(M-1:ℝ)*p ∧
    (∑ z : Bits M, chance z p * misses z) = 2*p+(M-2:ℝ)*p^2 :=
  GridSampling.first_moments M hM p hp hp1

theorem exponential_miss_fraction (p eps : ℝ) (hp : 0<p) (hp1 : p≤1) (he : 0<eps) :
    ∃ A b : ℝ, 0<A ∧ 0<b ∧ ∀ M : ℕ, 2≤M → tooFar M p eps ≤ A*Real.exp (-b*M) :=
  GridSampling.exponential_miss_fraction p eps hp hp1 he

theorem rounded_slack (B h Q error : ℝ) (hB : 0 ≤ B) (hq : 0 < Q) (hh : B*Q<h)
    (herr : error ≤ B/h) : error < 1/Q :=
  GridSampling.rounded_slack B h Q error hB hq hh herr

theorem universal_mesh (rows : List Halfplane) (B : ℕ) (hB : 1≤B)
    (normals : ∀ r ∈ rows, r.a.natAbs ≤ B ∧ r.b.natAbs ≤ B)
    (hb : bounded rows) (nonempty : ∃ x y, inside rows x y) :
    (∃ q : ℕ, 0<q ∧ q≤6*B^2 ∧ ∃ u v : ℤ, inside rows ((u:ℝ)/q) ((v:ℝ)/q)) ∧
    (∀ h : ℕ, 6*B^3<h → ∃ u v : ℤ, inside rows ((u:ℝ)/h) ((v:ℝ)/h)) :=
  GridSampling.universal_mesh rows B hB normals hb nonempty

theorem pam_envelope (levels : List ℕ) (pos : ∀ j ∈ levels, 0<j)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (free : Bool) :
    PamOptimum levels x y free (pamEnvelope levels x y) :=
  GridSampling.pam_envelope levels pos x y hx hy free

theorem pam_switch (j : ℕ) (x y : ℝ) :
    (44*(j:ℝ) < 50*(j:ℝ)-2*j*x-2*y ↔ y < (j:ℝ)*(3-x)) ∧
    (44*(j:ℝ) = 50*(j:ℝ)-2*j*x-2*y ↔ y = (j:ℝ)*(3-x)) :=
  GridSampling.pam_switch j x y

theorem fan_lattice (S T : Finset ℕ) (large : ∀ j ∈ S, 10 ≤ j) :
    (∃ x y : ℤ, FanCell S T x y) ↔ T = ∅ ∨ T = S :=
  GridSampling.fan_lattice S T large

theorem fan_count (S : Finset ℕ) (ne : S.Nonempty) (large : ∀ j ∈ S, 10 ≤ j) :
    ∃ cells grid : Finset (Finset ℕ),
      (∀ T, T ∈ cells ↔ ∃ x y : ℝ, FanCell S T x y) ∧
      (∀ T, T ∈ grid ↔ ∃ x y : ℤ, FanCell S T x y) ∧
      cells.card = S.card+1 ∧ grid.card = 2 ∧ (cells \ grid).card = S.card-1 :=
  GridSampling.fan_count S ne large

theorem matched_composition (n : ℕ) :
    (∀ b c, (pamRow (spread n) b).Perm (pamRow (concentrated n) c)) ∧
    (spread n).toFinset.card = n+1 ∧ (concentrated n).toFinset.card = 1 ∧
    (∀ j ∈ spread n, 10 ≤ j) ∧ (∀ j ∈ concentrated n, 10 ≤ j) :=
  GridSampling.matched_composition n

theorem exact_mixture (p : ℝ) (hp : 0 ≤ p) (hp' : p < 1) :
    ∃ n : ℕ, ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ q*((n:ℝ)/(n+2))=p :=
  GridSampling.exact_mixture p hp hp'

theorem attainable_probability (p ε : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 < ε) :
    ∃ n : ℕ, ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ |q*((n:ℝ)/(n+2))-p| < ε :=
  GridSampling.attainable_probability p ε hp hp' he

end GridSamplingChallenge
