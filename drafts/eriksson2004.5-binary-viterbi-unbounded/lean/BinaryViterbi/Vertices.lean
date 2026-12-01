import BinaryViterbi.Assembly

namespace BinaryViterbi

open Counts

theorem regime_order (r : ℕ) :
    0 < lowerEnd r ∧ lowerEnd r < midpoint r ∧
    midpoint r < upperEnd r ∧ upperEnd r ≤ 1 := by
  have h1 : (0 : ℝ) < 2 * r + 1 := by positivity
  have h2 : (0 : ℝ) < 2 * r + 2 := by positivity
  have h3 : (0 : ℝ) < 2 * r + 3 := by positivity
  refine ⟨by unfold lowerEnd; positivity, ?_, ?_, ?_⟩
  · exact (div_lt_div_iff₀ h3 h2).2 (by nlinarith)
  · exact (div_lt_div_iff₀ h2 h1).2 (by nlinarith)
  · exact (div_le_iff₀ h1).2 (by nlinarith)

theorem regime_max (k r : ℕ) (hk : 1 ≤ k) (hr : r ≤ k) {q : ℝ}
    (hl : lowerEnd r ≤ q) (hu : q ≤ upperEnd r) :
    ((construction k).leaves : ℝ) + rootedBest (skeleton k) q =
      intercept k r - q * slopeSize k r := by
  have ho := regime_order r
  have hq : 0 ≤ q := by linarith [ho.1]
  have hqu : q ≤ 1 := hu.trans ho.2.2.2
  have hrR : (r : ℝ) ≤ k := by exact_mod_cast hr
  have hprod : 1 ≤ (2 * r + 3 : ℝ) * q := by
    have := (div_le_iff₀ (show (0 : ℝ) < 2 * r + 3 by positivity)).1 hl
    nlinarith
  have hJ : 1 ≤ (2 * k + 3 : ℝ) * q := by nlinarith
  rw [support_formula k hk hq hqu hJ, hingeSum_regime k r hr hl hu]
  unfold intercept slopeSize
  ring

theorem regime_correct (k r : ℕ) (hk : 1 ≤ k) (hr : r ≤ k) {q : ℝ}
    (hl : lowerEnd r ≤ q) (hu : q ≤ upperEnd r) :
    (∀ x, Supports (construction k) x → x.b11 = 0 →
      x.faceScore q ≤ intercept k r - q * slopeSize k r) ∧
    ∃ x, Supports (construction k) x ∧ x.b11 = 0 ∧
      x.faceScore q = intercept k r - q * slopeSize k r := by
  have hc := full_faceBest_correct (skeleton k) q
  change (∀ x, Supports (construction k) x → x.b11 = 0 →
      x.faceScore q ≤ ((construction k).leaves : ℝ) + rootedBest (skeleton k) q) ∧
    ∃ x, Supports (construction k) x ∧ x.b11 = 0 ∧
      x.faceScore q = ((construction k).leaves : ℝ) + rootedBest (skeleton k) q at hc
  rwa [regime_max k r hk hr hl hu] at hc

/-- An affine function touching an affine upper bound inside its interval is identical. -/
theorem touching_line {a b c d lo mid hi : ℝ} (hl : lo < mid) (hu : mid < hi)
    (hlo : a + b * lo ≤ c + d * lo)
    (hhi : a + b * hi ≤ c + d * hi)
    (hmid : a + b * mid = c + d * mid) : a = c ∧ b = d := by
  have hb0 : 0 ≤ b - d := by
    by_contra h
    have hb : b - d < 0 := lt_of_not_ge h
    have hp : 0 < (b - d) * (lo - mid) := mul_pos_of_neg_of_neg hb (by linarith)
    nlinarith
  have hb1 : b - d ≤ 0 := by
    by_contra h
    have hb : 0 < b - d := lt_of_not_ge h
    have hp : 0 < (b - d) * (hi - mid) := mul_pos hb (by linarith)
    nlinarith
  have hbd : b = d := by linarith
  constructor
  · rw [hbd] at hmid
    linarith
  · exact hbd

/-- The two free face coordinates of every maximizer, in literal transition counts. -/
theorem optimal_profile (k r : ℕ) (hk : 1 ≤ k) (hr : r ≤ k) {x : Counts}
    (hx : Supports (construction k) x) (hz : x.b11 = 0)
    (hs : x.faceScore (midpoint r) =
      intercept k r - midpoint r * slopeSize k r) :
    (x.b10 : ℝ) = 2 * slopeSize k r ∧
    (x.b01 : ℝ) = intercept k r - 2 * slopeSize k r := by
  have ho := regime_order r
  have hl := (regime_correct k r hk hr (le_refl (lowerEnd r))
    (le_of_lt (ho.2.1.trans ho.2.2.1))).1 x hx hz
  have hu := (regime_correct k r hk hr
    (le_of_lt (ho.2.1.trans ho.2.2.1)) (le_refl (upperEnd r))).1 x hx hz
  have ht := touching_line (a := (x.b01 : ℝ) + x.b10) (b := -(x.b10 : ℝ) / 2)
    (c := intercept k r) (d := -slopeSize k r) ho.2.1 ho.2.2.1
    (by unfold Counts.faceScore at hl; nlinarith)
    (by unfold Counts.faceScore at hu; nlinarith)
    (by unfold Counts.faceScore at hs; nlinarith)
  constructor <;> nlinarith [ht.1, ht.2]

theorem face_unique (k r : ℕ) (hk : 1 ≤ k) (hr : r ≤ k) {x y : Counts}
    (hx : Supports (construction k) x) (hy : Supports (construction k) y)
    (hx0 : x.b11 = 0) (hy0 : y.b11 = 0)
    (hxS : x.faceScore (midpoint r) = intercept k r - midpoint r * slopeSize k r)
    (hyS : y.faceScore (midpoint r) = x.faceScore (midpoint r)) : y = x := by
  have hxp := optimal_profile k r hk hr hx hx0 hxS
  have hyp := optimal_profile k r hk hr hy hy0 (hyS.trans hxS)
  have h01 : y.b01 = x.b01 := by exact_mod_cast (hyp.2.trans hxp.2.symm)
  have h10 : y.b10 = x.b10 := by exact_mod_cast (hyp.1.trans hxp.1.symm)
  have hxt := supports_total hx
  have hyt := supports_total hy
  apply Counts.ext
  · unfold Counts.total at hxt hyt
    omega
  · exact h01
  · exact h10
  · omega

theorem faceScore_nonneg {q : ℝ} (hqu : q ≤ 1) (x : Counts) : 0 ≤ x.faceScore q := by
  have h0 : 0 ≤ (x.b01 : ℝ) := Nat.cast_nonneg _
  have h1 : 0 ≤ (x.b10 : ℝ) := Nat.cast_nonneg _
  have hp : 0 ≤ (1 - q / 2) * (x.b10 : ℝ) := mul_nonneg (by linarith) h1
  unfold Counts.faceScore
  linarith

theorem faceScore_le_total {q : ℝ} (hq : 0 ≤ q) (x : Counts) :
    x.faceScore q ≤ (x.total : ℝ) := by
  have h00 : 0 ≤ (x.b00 : ℝ) := Nat.cast_nonneg _
  have h10 : 0 ≤ (x.b10 : ℝ) := Nat.cast_nonneg _
  have h11 : 0 ≤ (x.b11 : ℝ) := Nat.cast_nonneg _
  unfold Counts.faceScore Counts.total
  push_cast
  nlinarith

/-- A finite penalty exposes the same face maximizer in the whole four-count polytope. -/
theorem nonface_negative {t : Tree} {q : ℝ} (hq : 0 ≤ q) {x : Counts}
    (hx : Supports t x) (h11 : x.b11 ≠ 0) : x.fullScore t.nodes q < 0 := by
  have ht : (x.total : ℝ) + 1 = t.nodes := by exact_mod_cast supports_total hx
  have hn : 0 < (t.nodes : ℝ) := by exact_mod_cast nodes_pos t
  have h11R : (1 : ℝ) ≤ x.b11 := by exact_mod_cast (show 1 ≤ x.b11 by omega)
  have hs := faceScore_le_total hq x
  have hp : (t.nodes : ℝ) ≤ (t.nodes : ℝ) * x.b11 := by nlinarith
  unfold Counts.fullScore
  linarith

theorem full_unique (k r : ℕ) (hk : 1 ≤ k) (hr : r ≤ k) {x : Counts}
    (hx : Supports (construction k) x) (hz : x.b11 = 0)
    (hs : x.faceScore (midpoint r) = intercept k r - midpoint r * slopeSize k r) :
    ∀ y, Supports (construction k) y → y ≠ x →
      y.fullScore (construction k).nodes (midpoint r) <
      x.fullScore (construction k).nodes (midpoint r) := by
  intro y hy hne
  have ho := regime_order r
  have hq : 0 ≤ midpoint r := by linarith [ho.1, ho.2.1]
  have hqu : midpoint r ≤ 1 := (le_of_lt ho.2.2.1).trans ho.2.2.2
  have hxscore : x.fullScore (construction k).nodes (midpoint r) =
      x.faceScore (midpoint r) := by simp [Counts.fullScore, hz]
  rw [hxscore]
  by_cases hy0 : y.b11 = 0
  · have hle := (regime_correct k r hk hr ho.2.1.le ho.2.2.1.le).1 y hy hy0
    have hyScore : y.fullScore (construction k).nodes (midpoint r) =
        y.faceScore (midpoint r) := by simp [Counts.fullScore, hy0]
    rw [hyScore]
    by_contra hnot
    have hge : x.faceScore (midpoint r) ≤ y.faceScore (midpoint r) := le_of_not_gt hnot
    have heq : y.faceScore (midpoint r) = x.faceScore (midpoint r) := by linarith
    exact hne (face_unique k r hk hr hx hy hz hy0 hs heq)
  · exact (nonface_negative hq hy hy0).trans_le (faceScore_nonneg hqu x)

theorem point_injective : Function.Injective Counts.point := by
  intro x y h
  apply Counts.ext
  · have hc := congrFun h 0
    simpa [Counts.point] using hc
  · have hc := congrFun h 1
    simpa [Counts.point] using hc
  · have hc := congrFun h 2
    simpa [Counts.point] using hc
  · have hc := congrFun h 3
    simpa [Counts.point] using hc

noncomputable def scoreMap (n : ℕ) (q : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj 1 + (1 - q / 2) • LinearMap.proj 2 - (n : ℝ) • LinearMap.proj 3

@[simp] theorem scoreMap_point (n : ℕ) (q : ℝ) (x : Counts) :
    scoreMap n q x.point = x.fullScore n q := by
  simp [scoreMap, Counts.point, Counts.fullScore, Counts.faceScore]

/-- A strict linear maximizer on the generating set is an actual convex-hull vertex. -/
theorem strict_support_extreme {S : Set (Fin 4 → ℝ)} {v : Fin 4 → ℝ}
    (hv : v ∈ S) (l : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hs : ∀ z ∈ S, z ≠ v → l z < l v) :
    v ∈ (convexHull ℝ S).extremePoints ℝ := by
  let C : Set (Fin 4 → ℝ) := {z | z = v ∨ l z < l v}
  have hC : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    change x = v ∨ l x < l v at hx
    change y = v ∨ l y < l v at hy
    change a • x + b • y = v ∨ l (a • x + b • y) < l v
    by_cases ha0 : a = 0
    · subst a
      have hb1 : b = 1 := by linarith
      simpa [hb1] using hy
    by_cases hb0 : b = 0
    · subst b
      have ha1 : a = 1 := by linarith
      simpa [ha1] using hx
    have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hbal : a * l v + b * l v = l v := by
      rw [← add_mul, hab, one_mul]
    rcases hx with rfl | hxl
    · rcases hy with rfl | hyl
      · left
        rw [← add_smul, hab, one_smul]
      · right
        have hp : 0 < b * (l x - l y) := mul_pos hbp (by linarith)
        simp only [map_add, map_smul, smul_eq_mul]
        nlinarith
    · right
      have hyl : l y ≤ l v := by rcases hy with rfl | hy; exact le_rfl; exact hy.le
      have hp : 0 < a * (l v - l x) := mul_pos hap (by linarith)
      have hn : 0 ≤ b * (l v - l y) := mul_nonneg hb (by linarith)
      simp only [map_add, map_smul, smul_eq_mul]
      nlinarith
  have hSC : S ⊆ C := by
    intro z hz
    by_cases heq : z = v
    · exact Or.inl heq
    · exact Or.inr (hs z hz heq)
  have hHull : convexHull ℝ S ⊆ C := convexHull_min hSC hC
  apply mem_extremePoints_iff_left.2
  refine ⟨subset_convexHull ℝ S hv, ?_⟩
  intro x hx y hy hseg
  rcases hHull hx with heq | hlt
  · exact heq
  · have hyl : l y ≤ l v := by
      rcases hHull hy with rfl | hylt
      · exact le_rfl
      · exact hylt.le
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
    have hm := congrArg l heq
    simp only [map_add, map_smul, smul_eq_mul] at hm
    have hbal : a * l v + b * l v = l v := by
      rw [← add_mul, hab, one_mul]
    have hp : 0 < a * (l v - l x) := mul_pos ha (by linarith)
    have hn : 0 ≤ b * (l v - l y) := mul_nonneg hb.le (by linarith)
    exfalso
    nlinarith

theorem maximizer_is_vertex (k r : ℕ) (hk : 1 ≤ k) (hr : r ≤ k) {x : Counts}
    (hx : Supports (construction k) x) (hz : x.b11 = 0)
    (hs : x.faceScore (midpoint r) = intercept k r - midpoint r * slopeSize k r) :
    x.point ∈ (polytope (construction k)).extremePoints ℝ := by
  apply strict_support_extreme (S := pointSet (construction k))
    (v := x.point) ⟨x, hx, rfl⟩ (scoreMap (construction k).nodes (midpoint r))
  intro z hzset hne
  obtain ⟨y, hy, rfl⟩ := hzset
  have hxy : y ≠ x := by intro heq; apply hne; exact congrArg Counts.point heq
  simpa only [scoreMap_point] using full_unique k r hk hr hx hz hs y hy hxy

/-- Explicitly many different exposed profiles, hence vertices of the literal model polytope. -/
theorem many_vertices (k : ℕ) (hk : 1 ≤ k) :
    ∃ f : Fin (k + 1) → Counts,
      Function.Injective (fun i => (f i).point) ∧
      ∀ i, Supports (construction k) (f i) ∧ (f i).b11 = 0 ∧
        ((f i).b10 : ℝ) = 2 * slopeSize k i.val ∧
        ((f i).b01 : ℝ) = intercept k i.val - 2 * slopeSize k i.val ∧
        (f i).point ∈ (polytope (construction k)).extremePoints ℝ := by
  classical
  have witnesses : ∀ i : Fin (k + 1), ∃ x, Supports (construction k) x ∧ x.b11 = 0 ∧
      x.faceScore (midpoint i.val) =
        intercept k i.val - midpoint i.val * slopeSize k i.val := by
    intro i
    have hi : i.val ≤ k := by omega
    have ho := regime_order i.val
    exact (regime_correct k i.val hk hi ho.2.1.le ho.2.2.1.le).2
  choose f hf using witnesses
  have profiles : ∀ i : Fin (k + 1),
      ((f i).b10 : ℝ) = 2 * slopeSize k i.val ∧
      ((f i).b01 : ℝ) = intercept k i.val - 2 * slopeSize k i.val := by
    intro i
    exact optimal_profile k i.val hk (by omega) (hf i).1 (hf i).2.1 (hf i).2.2
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    have heq : f i = f j := point_injective hij
    have hsize : slopeSize k i.val = slopeSize k j.val := by
      have hi := (profiles i).1
      have hj := (profiles j).1
      rw [heq] at hi
      linarith
    unfold slopeSize at hsize
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have hfactor : ((i.val : ℝ) - j.val) * ((i.val : ℝ) + j.val + 2) = 0 := by
      nlinarith [hsize]
    have hvalR : (i.val : ℝ) = j.val := by
      rcases mul_eq_zero.mp hfactor with hzero | hzero
      · exact sub_eq_zero.mp hzero
      · linarith
    have hval : i.val = j.val := by exact_mod_cast hvalR
    exact Fin.ext hval
  · intro i
    exact ⟨(hf i).1, (hf i).2.1, (profiles i).1, (profiles i).2,
      maximizer_is_vertex k i.val hk (by omega) (hf i).1 (hf i).2.1 (hf i).2.2⟩

/-- Eriksson's proposed uniform bound fails even on rooted full binary trees. -/
theorem binary_vertices_unbounded (B : ℕ) :
    ∃ t : Tree, ∃ f : Fin (B + 2) → (Fin 4 → ℝ),
      t.nodes + 1 = 30 * (B + 1) * (B + 1) + 42 * (B + 1) ∧
      Function.Injective f ∧ ∀ i, f i ∈ (polytope t).extremePoints ℝ := by
  obtain ⟨f, hi, hv⟩ := many_vertices (B + 1) (by omega)
  refine ⟨construction (B + 1), fun i => (f i).point, ?_, hi, ?_⟩
  · exact (construction_size (B + 1) (by omega)).1
  · intro i
    exact (hv i).2.2.2.2

end BinaryViterbi
