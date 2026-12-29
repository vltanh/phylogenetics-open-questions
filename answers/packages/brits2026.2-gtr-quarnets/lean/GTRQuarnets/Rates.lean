module

public import GTRQuarnets.Kernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X : Type} [Fintype X] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

theorem Rates.strict (r : Rates d) {t : ℝ} (ht : 0 < t) : (r.edge t).strict := by
  intro i hi
  exact Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos (neg_neg_of_pos (r.pos i hi)) ht)

variable {Ω : Type} [Fintype Ω]

theorem Paths.antitone (p : Paths Ω) : StrictAnti p.factor := by
  intro x y lt
  have ne : Finset.univ.Nonempty (α := Ω) := by
    by_contra he
    have e := Finset.not_nonempty_iff_eq_empty.mp he
    have t := p.total
    simp [e] at t
  apply Finset.sum_lt_sum_of_nonempty ne
  intro s _
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right (neg_lt_neg lt) (p.long s))) (p.pos s)

theorem Paths.unit (p : Paths Ω) : p.factor 0 = 1 := by
  simp [factor, p.total]

omit [Fintype X] in
theorem Paths.pair_average (pi : X → ℝ) (phi : Mode d → X → ℝ) (p : Paths Ω)
    (r : Rates d) (x y : X) :
    ∑ s, p.weight s * kernel pi phi (r.edge (p.length s)).val x y =
      kernel pi phi (p.pair r) x y := by
  simp only [kernel, pair, factor, Rates.edge, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem supported (h : stationaryBasis pi phi) {g : X → ℝ} (nz : ∃ x, g x ≠ 0) :
    ∃ i, coeff pi phi g i ≠ 0 := by
  obtain ⟨x, hx⟩ := nz
  by_contra! hall
  apply hx
  rw [h.2.2.2.2 g x]
  change ∑ i, coeff pi phi g i * phi i x = 0
  simp [hall]

theorem mode_nonzero (h : stationaryBasis pi phi) (i : Mode d) : ∃ x, phi i x ≠ 0 := by
  by_contra! hall
  have e := h.2.2.2.1 i i
  simp [hall] at e

theorem Paths.eigenspace (p : Paths Ω) (r : Rates d) (h : stationaryBasis pi phi)
    (g : X → ℝ) (nz : ∃ x, g x ≠ 0) (c : ℝ)
    (eig : ∀ x, act (kernel pi phi (p.pair r)) g x = c * g x) :
    ∃ u, p.factor u = c ∧ (∀ i, coeff pi phi g i ≠ 0 → r.val i = u) ∧
      ∀ t x, act (kernel pi phi (r.edge t).val) g x = Real.exp (-u * t) * g x := by
  obtain ⟨i, hi⟩ := supported h nz
  have e : p.factor (r.val i) = c := eigen_support h _ g c eig hi
  have same : ∀ j, coeff pi phi g j ≠ 0 → r.val j = r.val i := by
    intro j hj
    apply p.antitone.injective
    exact (eigen_support h _ g c eig hj).trans e.symm
  refine ⟨r.val i, e, same, ?_⟩
  intro t x
  apply eigen_lift h
  intro j hj
  simp [Rates.edge, same j hj]

/-- Any observed orthonormal eigenbasis of one pair can be used for every edge. -/
theorem shared_basis (h : stationaryBasis pi phi) (p : Paths Ω) (r : Rates d)
    {psi : Mode d → X → ℝ} (hpsi : stationaryBasis pi psi)
    (a : Spectrum d) (observed : kernel pi phi (p.pair r) = kernel pi psi a) :
    ∃ r' : Rates d, p.pair r' = a ∧
      ∀ t, kernel pi phi (r.edge t).val = kernel pi psi (r'.edge t).val := by
  have eig (i : Mode d) (x : X) :
      act (kernel pi phi (p.pair r)) (psi i) x = a i * psi i x := by
    rw [observed, act_mode hpsi]
  choose u e same useEdge using
    fun i => p.eigenspace r h (psi i) (mode_nonzero hpsi i) (a i) (eig i)
  have u0 : u 0 = 0 := by
    have hc : coeff pi phi (psi 0) 0 ≠ 0 := by
      simp [coeff, h.2.2.1, hpsi.2.2.1, h.2.1]
    exact (same 0 0 hc).symm.trans r.zero
  have up (i : Mode d) (hi : i ≠ 0) : 0 < u i := by
    obtain ⟨j, hj⟩ := supported h (mode_nonzero hpsi i)
    rw [← same i j hj]
    apply r.pos
    intro ej
    subst j
    apply hj
    simpa [coeff, h.2.2.1, hpsi.2.2.1, hi] using hpsi.2.2.2.1 i 0
  refine ⟨⟨u, u0, up⟩, funext e, ?_⟩
  intro t
  apply recover_kernel hpsi
  exact fun i x => useEdge i t x

theorem double_triangle_exception_unique (r s k lambda : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hk : 0 < k) (hlambda : 0 < lambda) :
    ∀ ell ell' : ℝ, bridgeFactor r s k lambda ell = 1 →
      bridgeFactor r s k lambda ell' = 1 → ell = ell' := by
  intro ell ell' e e'
  have h := mul_left_cancel₀ (mul_pos (mul_pos hr hs) hk).ne' (e.trans e'.symm)
  exact mul_left_cancel₀ (neg_ne_zero.mpr hlambda.ne') (Real.exp_injective h)

end GTRQuarnets
