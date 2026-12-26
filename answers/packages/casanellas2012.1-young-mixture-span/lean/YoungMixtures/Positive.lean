import YoungMixtures.Construction

noncomputable section
open scoped BigOperators Classical
open Polynomial

namespace YoungMixtures

/-- The same parameter is used on the root and every edge. -/
def smoothValue (ε a u : ℝ) : ℝ := (1 - ε) * a + ε * u

def affinePolynomial (a u : ℝ) : Polynomial ℝ := C a + X * C (u - a)

theorem affinePolynomial_eval (a u ε : ℝ) :
    (affinePolynomial a u).eval ε = smoothValue ε a u := by
  simp only [affinePolynomial, eval_add, eval_C, eval_mul, eval_X, smoothValue]
  ring

theorem affinePolynomial_degree (a u : ℝ) : (affinePolynomial a u).natDegree ≤ 1 := by
  apply le_trans (Polynomial.natDegree_add_le _ _)
  apply max_le
  · simp
  · exact le_trans Polynomial.natDegree_mul_le (by simp)

theorem smoothValue_pos {ε a u : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (ha : 0 ≤ a) (hu : 0 < u) : 0 < smoothValue ε a u := by
  exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt (sub_pos.mpr hε')) ha)
    (mul_pos hε hu)

namespace Tree
variable {B : Type} [Fintype B]

def smoothParams : (T : Tree) → T.Params B ℝ → ℝ → T.Params B ℝ
  | .leaf, _, _ => ()
  | .node _ _ children, θ, ε => fun j =>
      (fun b s => smoothValue ε ((θ j).1 b s) (uniform s),
       smoothParams (children j) (θ j).2 ε)

def polynomialParams : (T : Tree) → T.Params B ℝ → T.Params B (Polynomial ℝ)
  | .leaf, _ => ()
  | .node _ _ children, θ => fun j =>
      (fun b s => affinePolynomial ((θ j).1 b s) (uniform s),
       polynomialParams (children j) (θ j).2)

theorem smoothParams_invariant (G : Subgroup (Equiv.Perm B)) (T : Tree)
    (θ : T.Params B ℝ) (hθ : T.InvariantParams G θ) (ε : ℝ) :
    T.InvariantParams G (T.smoothParams θ ε) := by
  induction T with
  | leaf => trivial
  | node J fin children ih =>
      intro j
      refine ⟨?_,ih j (θ j).2 (hθ j).2⟩
      intro g hg b s
      simp only [smoothParams, (hθ j).1 g hg b s, uniform]

theorem smoothParams_stochastic [Nonempty B] (T : Tree) (θ : T.Params B ℝ)
    (hθ : T.StochasticParams θ) (ε : ℝ) : T.StochasticParams (T.smoothParams θ ε) := by
  induction T with
  | leaf => trivial
  | node J fin children ih =>
      intro j
      refine ⟨?_,ih j (θ j).2 (hθ j).2⟩
      intro b
      change (∑ s, ((1 - ε) * (θ j).1 b s + ε * uniform s)) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (hθ j).1 b, uniform_total]
      ring

theorem smoothParams_positive [Nonempty B] (T : Tree) (θ : T.Params B ℝ)
    (hθ : T.NonnegativeParams θ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    T.PositiveParams (T.smoothParams θ ε) := by
  induction T with
  | leaf => trivial
  | node J fin children ih =>
      intro j
      exact ⟨fun b s => smoothValue_pos hε hε' ((hθ j).1 b s) (uniform_pos s),
        ih j (θ j).2 (hθ j).2⟩

@[simp] theorem smoothParams_zero (T : Tree) (θ : T.Params B ℝ) :
    T.smoothParams θ 0 = θ := by
  induction T with
  | leaf => cases θ; rfl
  | node J fin children ih =>
      funext j
      apply Prod.ext
      · funext b s
        simp [smoothParams, smoothValue]
      · exact ih j (θ j).2

theorem polynomialParams_eval (T : Tree) (θ : T.Params B ℝ)
    (b : B) (x : T.Leaves → B) (ε : ℝ) :
    (T.conditional (T.polynomialParams θ) b x).eval ε =
      T.conditional (T.smoothParams θ ε) b x := by
  induction T generalizing b with
  | leaf =>
      change Unit → B at x
      change (if b = x () then (1 : Polynomial ℝ) else 0).eval ε = (if b = x () then 1 else 0)
      split <;> simp_all
  | node J fin children ih =>
      letI := fin
      simp only [conditional, polynomialParams, smoothParams, eval_prod, eval_finsetSum,
        eval_mul, affinePolynomial_eval]
      apply Finset.prod_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro s hs
      rw [ih j (θ j).2 s (fun l => x ⟨j,l⟩)]

theorem polynomialParams_degree (T : Tree) (θ : T.Params B ℝ)
    (b : B) (x : T.Leaves → B) :
    (T.conditional (T.polynomialParams θ) b x).natDegree ≤ T.edgeCount := by
  induction T generalizing b with
  | leaf =>
      change Unit → B at x
      change (if b = x () then (1 : Polynomial ℝ) else 0).natDegree ≤ 0
      split <;> simp
  | node J fin children ih =>
      letI := fin
      change (∏ j, ∑ s, affinePolynomial ((θ j).1 b s) (uniform s) *
        (children j).conditional ((children j).polynomialParams (θ j).2)
          s (fun l => x ⟨j,l⟩)).natDegree ≤ ∑ j, ((children j).edgeCount + 1)
      apply le_trans (Polynomial.natDegree_prod_le _ _)
      apply Finset.sum_le_sum
      intro j hj
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro s hs
      have h := Polynomial.natDegree_mul_le
        (p := affinePolynomial ((θ j).1 b s) (uniform s))
        (q := (children j).conditional ((children j).polynomialParams (θ j).2)
          s (fun l => x ⟨j,l⟩))
      have ha := affinePolynomial_degree ((θ j).1 b s) (uniform s)
      have hb := ih j (θ j).2 s (fun l => x ⟨j,l⟩)
      omega

end Tree

namespace Model
variable {B I : Type} [Fintype B] [Nonempty B] {G : Subgroup (Equiv.Perm B)}

def smooth (M : Model B I ℝ G) (ε : ℝ) : Model B I ℝ G where
  tree := M.tree
  labels := M.labels
  root := fun b => smoothValue ε (M.root b) (uniform b)
  params := M.tree.smoothParams M.params ε
  proper := M.proper
  root_invariant := by
    intro g hg b
    simp only [M.root_invariant g hg b, uniform]
  params_invariant := M.tree.smoothParams_invariant G M.params M.params_invariant ε
  root_total := by
    change (∑ b, ((1 - ε) * M.root b + ε * uniform b)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      M.root_total, uniform_total]
    ring
  params_stochastic := M.tree.smoothParams_stochastic M.params M.params_stochastic ε

theorem smooth_positive (M : Model B I ℝ G) (hM : M.Nonnegative)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) : (M.smooth ε).Positive :=
  ⟨fun b => smoothValue_pos hε hε' (hM.1 b) (uniform_pos b),
    M.tree.smoothParams_positive M.params hM.2 hε hε'⟩

@[simp] theorem smooth_zero_spectrum (M : Model B I ℝ G) :
    (M.smooth 0).spectrum = M.spectrum := by
  simp [smooth, spectrum, smoothValue]

def spectrumPolynomial (M : Model B I ℝ G) (x : I → B) : Polynomial ℝ :=
  M.tree.distribution M.labels (fun b => affinePolynomial (M.root b) (uniform b))
    (M.tree.polynomialParams M.params) x

theorem spectrumPolynomial_eval (M : Model B I ℝ G) (x : I → B) (ε : ℝ) :
    (M.spectrumPolynomial x).eval ε = (M.smooth ε).spectrum x := by
  simp only [spectrumPolynomial, Tree.distribution, eval_finsetSum, eval_mul,
    affinePolynomial_eval, Tree.polynomialParams_eval]
  rfl

theorem spectrumPolynomial_degree (M : Model B I ℝ G) (x : I → B) :
    (M.spectrumPolynomial x).natDegree ≤ M.tree.edgeCount + 1 := by
  unfold spectrumPolynomial Tree.distribution
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro b hb
  have h := Polynomial.natDegree_mul_le
    (p := affinePolynomial (M.root b) (uniform b))
    (q := M.tree.conditional (M.tree.polynomialParams M.params) b (x ∘ M.labels))
  have ha := affinePolynomial_degree (M.root b) (uniform b)
  have hdegree := M.tree.polynomialParams_degree M.params b (x ∘ M.labels)
  calc
    _ ≤ (affinePolynomial (M.root b) (uniform b)).natDegree +
        (M.tree.conditional (M.tree.polynomialParams M.params) b (x ∘ M.labels)).natDegree := h
    _ ≤ _ := by omega

theorem spectrum_mem_positiveSpan (M : Model B I ℝ G) (hM : M.Positive) :
    M.spectrum ∈ positiveSpan G := by
  apply Submodule.subset_span
  exact ⟨M.tree,M.labels,M.root,M.params,M.proper,M.root_invariant,
    M.params_invariant,hM.1,M.root_total,hM.2,M.params_stochastic,rfl⟩

end Model

/-- Interpolation nodes lie strictly inside the admissible positive interval. -/
def interpolationNode (n : ℕ) (i : Fin n) : ℝ := (i.val + 1 : ℝ) / (n + 1 : ℝ)

theorem interpolationNode_bounds (n : ℕ) (i : Fin n) :
    0 < interpolationNode n i ∧ interpolationNode n i < 1 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨div_pos (by positivity) hn,?_⟩
  apply (div_lt_one hn).mpr
  exact_mod_cast Nat.add_lt_add_right i.isLt 1

theorem interpolationNode_injective (n : ℕ) : Function.Injective (interpolationNode n) := by
  intro i j h
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hh : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 := (div_left_inj₀ hn).mp h
  apply Fin.ext
  exact_mod_cast add_right_cancel hh

def interpolationWeight (n : ℕ) (i : Fin n) : ℝ :=
  (Lagrange.basis Finset.univ (interpolationNode n) i).eval 0

theorem interpolate_at_zero (d : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ d) :
    p.eval 0 = ∑ i : Fin (d + 1), interpolationWeight (d + 1) i *
      p.eval (interpolationNode (d + 1) i) := by
  have hdeg : p.degree < ((Finset.univ : Finset (Fin (d + 1))).card : WithBot ℕ) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have hpoly := Lagrange.eq_interpolate
    (s := (Finset.univ : Finset (Fin (d + 1))))
    (v := interpolationNode (d + 1))
    (interpolationNode_injective (d + 1)).injOn hdeg
  have h := congrArg (Polynomial.eval 0) hpoly
  simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, interpolationWeight, mul_comm] using h

namespace Model
variable {B I : Type} [Fintype B] [Nonempty B] {G : Subgroup (Equiv.Perm B)}

/-- Exact finite representation, with the topology fixed throughout interpolation. -/
theorem positive_interpolation (M : Model B I ℝ G) :
    M.spectrum = ∑ i : Fin (M.tree.edgeCount + 2),
      interpolationWeight (M.tree.edgeCount + 2) i •
        (M.smooth (interpolationNode (M.tree.edgeCount + 2) i)).spectrum := by
  funext x
  have h := interpolate_at_zero (M.tree.edgeCount + 1) (M.spectrumPolynomial x)
    (M.spectrumPolynomial_degree x)
  simpa only [Nat.add_assoc, Nat.reduceAdd, spectrumPolynomial_eval,
    smooth_zero_spectrum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

theorem nonnegative_mem_positiveSpan (M : Model B I ℝ G) (hM : M.Nonnegative) :
    M.spectrum ∈ positiveSpan G := by
  rw [positive_interpolation]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  exact (M.smooth _).spectrum_mem_positiveSpan
    (M.smooth_positive hM (interpolationNode_bounds _ i).1
      (interpolationNode_bounds _ i).2)

theorem positive_interpolation_size [Fintype I] (M : Model B I ℝ G) :
    M.tree.edgeCount + 2 ≤ 2 * Fintype.card I := by
  rw [← Fintype.card_congr M.labels]
  exact M.tree.proper_edge_bound M.proper

end Model

end YoungMixtures
