module
public import GridSampling.Defs
public noncomputable section
namespace GridSampling
open scoped BigOperators

theorem strict_grid (a b c x y h : ℤ) (hh : 0 < h) :
    (a:ℝ)*((x:ℝ)/h)+(b:ℝ)*((y:ℝ)/h)<c ↔ a*x+b*y ≤ h*c-1 := by
  have hr : (0:ℝ) < h := by exact_mod_cast hh
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_lt_iff₀ hr]
  have eq : ((a:ℝ)*x+b*y < c*h) ↔ a*x+b*y<c*h := by exact_mod_cast Iff.rfl
  rw [eq, mul_comm c h]
  omega

theorem marker_index (U i j : ℕ) (forward : i*(U+1) ≤ j*(U+1)+U)
    (backward : j*(U+1) ≤ i*(U+1)+U) : i=j := by
  rcases lt_trichotomy i j with less | eq | more
  · have := Nat.mul_le_mul_right (U+1) (Nat.succ_le_of_lt less)
    rw [Nat.succ_mul] at this
    omega
  · exact eq
  · have := Nat.mul_le_mul_right (U+1) (Nat.succ_le_of_lt more)
    rw [Nat.succ_mul] at this
    omega

theorem delimiter_length (U : ℕ) : (delimiter U).length=(U+1)^2 := by
  simp [delimiter, pow_two, List.length_flatten]

theorem alternating_length (j : ℕ) (side : Bool) : (word j side).length=2*j+1 := by
  cases side <;> simp [word, List.length_flatten] <;> omega

theorem synchronized_envelope (levels : List ℕ) (pos : ∀ j ∈ levels, 0<j)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (free : Bool) :
    Optimum levels x y free (envelope levels x y) := by
  -- Pending: extract the ordered delimiter matching from an arbitrary list alignment.
  -- Apply marker_index inside every delimiter; cut there and optimize the alternating words.
  sorry

theorem integral_strip (a b L : ℕ) (ha : 3 ≤ a) (hab : a < b) (hb : b ≤ L) :
    (∃ x y : ℕ, 0<x ∧ x<L ∧ 0<y ∧ y<L ∧ a<x+y ∧ x+y<b) ↔ a+1<b := by
  constructor
  · rintro ⟨x,y,hx,hx',hy,hy',h1,h2⟩
    omega
  · intro h
    exact ⟨1,a,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem counts_from_gaps (M : ℕ) (hM : 2 ≤ M) (z : Bits M) :
    let selected := ((List.range (M+1)).filter (fun i => bit z i)).map (·+3)
    let gaps := selected.zip selected.tail
    gaps.length = strips z ∧
      (gaps.filter (fun ab => decide (ab.1+1=ab.2))).length = misses z := by
  -- Pending: enumerate consecutive selected levels, including both fixed endpoints.
  sorry

theorem exact_pg_function (M : ℕ) (hM : 2 ≤ M) (p u v : ℝ) :
    (∑ z : Bits M, chance z p * u^(strips z) * v^(misses z)) =
      let s := (transfer p u v)^[M-1] (0,u)
      s.1+v*s.2 := by
  -- Pending: induct on the remaining internal bits, distinguishing previous bit zero/one.
  sorry

theorem first_moments (M : ℕ) (hM : 2 ≤ M) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ z : Bits M, chance z p * strips z) = 1+(M-1:ℝ)*p ∧
    (∑ z : Bits M, chance z p * misses z) = 2*p+(M-2:ℝ)*p^2 := by
  -- Pending: sum individual and adjacent indicators under the finite product law.
  sorry

theorem exponential_miss_fraction (p eps : ℝ) (hp : 0<p) (hp1 : p≤1) (he : 0<eps) :
    ∃ A b : ℝ, 0<A ∧ 0<b ∧ ∀ M : ℕ, 2≤M → tooFar M p eps ≤ A*Real.exp (-b*M) := by
  -- Pending: separate even and odd products and apply the bounded-sums inequality.
  sorry

theorem rounded_slack (B h Q error : ℝ) (hB : 0 ≤ B) (hq : 0 < Q) (hh : B*Q<h)
    (herr : error ≤ B/h) : error < 1/Q := by
  have hpos : 0 < h := lt_of_le_of_lt (mul_nonneg hB hq.le) hh
  apply lt_of_le_of_lt herr
  rw [div_lt_div_iff₀ hpos hq]
  simpa using hh

theorem universal_mesh (rows : List Halfplane) (B : ℕ) (hB : 1≤B)
    (normals : ∀ r ∈ rows, r.a.natAbs ≤ B ∧ r.b.natAbs ≤ B)
    (hb : bounded rows) (nonempty : ∃ x y, inside rows x y) :
    (∃ q : ℕ, 0<q ∧ q≤6*B^2 ∧ ∃ u v : ℤ, inside rows ((u:ℝ)/q) ((v:ℝ)/q)) ∧
    (∀ h : ℕ, 6*B^3<h → ∃ u v : ℤ, inside rows ((u:ℝ)/h) ((v:ℝ)/h)) := by
  -- Pending: choose three noncollinear vertices, clear bounded determinants, round the mediant.
  sorry
end GridSampling
