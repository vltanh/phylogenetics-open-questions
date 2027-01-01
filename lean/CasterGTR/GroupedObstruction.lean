module

public import CasterGTR.GroupRates

/-! # Obstruction when equally fast modes are proportional on each class -/

@[expose] public noncomputable section

open MeasureTheory Phylogenetics Wastral Finset Filter
open Real (exp exp_add exp_pos)
open scoped Classical

namespace CasterGTR.History

variable {α : Type*} [Fintype α] [DecidableEq α]
  {π : α → ℝ} {Q : Matrix α α ℝ} {b : Module.Basis α ℝ (α → ℝ)} {f : α → ℝ}
  {v : Leaves → ℝ} {r : ℝ}

def blockMoment (f : α → ℝ) (K : ℝ → α → α → ℝ) (b : Module.Basis α ℝ (α → ℝ))
    (c : Modes α → ℝ) (d : Modes (Set.range f)) (x : ℝ) (q : Fin 3) :=
  ∑ n : Fiber f d, c n.val * internal K b n.val x q

omit [DecidableEq α] in
private theorem block_exchange {K : ℝ → α → α → ℝ} {x : ℝ}
    (hminor : ∀ i j, f i = f j → ∀ u w, K x u w ≠ 0 → b i u * b j w = b j u * b i w)
    (c : Modes α → ℝ) (d : Modes (Set.range f)) (p q : Fin 3)
    (he : d (mate 0 p) = d (mate 0 q)) :
    blockMoment f K b c d x p = blockMoment f K b c d x q := by
  refine sum_congr rfl fun n _ => congrArg (c n.val * ·) ?_
  refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
  by_cases h : K x u w = 0
  · rw [h, zero_mul, zero_mul]
  have h' := hminor (n.val (mate 0 p)) (n.val (mate 0 q))
    (by rw [fiber_value n, fiber_value n, he]) u w h
  apply congrArg (K x u w * ·)
  fin_cases p <;> fin_cases q <;> try rfl
  all_goals
    simp only [mate, Fin.reduceFinMk, Fin.zero_eta, Fin.reduceAdd, Matrix.cons_val] at h' ⊢
    grind

omit [DecidableEq α] in
private theorem block_resolve {K : ℝ → α → α → ℝ} {x : ℝ} (hx : 0 < x)
    (hminor : ∀ i j, f i = f j → ∀ u w, K x u w ≠ 0 → b i u * b j w = b j u * b i w)
    (c : Modes α → ℝ) (d : Modes (Set.range f))
    (coeff : ∀ o, (∑ q, singletonFactor Subtype.val d x (mate o q) *
      blockMoment f K b c d x q) = 0) :
    ∀ q, blockMoment f K b c d x q = 0 := by
  let z := singletonFactor Subtype.val d x
  let M := blockMoment f K b c d x
  have exch (p q : Fin 3) (h : z (mate 0 p) = z (mate 0 q)) : M p = M q :=
    block_exchange hminor c d p q (Subtype.ext (mul_right_cancel₀ hx.ne'
      (neg_injective (Real.exp_injective h))))
  have row (o : Leaves) :
      z (mate o 0) * M 0 + z (mate o 1) * M 1 + z (mate o 2) * M 2 = 0 := by
    simpa only [Fin.sum_univ_three] using coeff o
  obtain ⟨h₀,h₁,h₂⟩ := resolve_outgroups (a := z 0) (b := z 1) (c := z 2) (d := z 3)
    (exp_pos _) (exp_pos _) (exp_pos _) (exp_pos _) (exch 0 1) (exch 0 2) (exch 1 2)
    (row 0) (row 1) (row 2) (row 3)
  intro q
  fin_cases q
  · exact h₀
  · exact h₁
  · exact h₂

private theorem block_expand (hm : ∀ i, Repeated.Mode Q (f i) (b i))
    (π : α → ℝ) (m : Modes α) (c : Modes α → ℝ) (o : Leaves) (x : ℝ) :
    ∑ q, singletonFactor Subtype.val (labels f m) x (mate o q) *
      blockMoment f (joint π Q) b c (labels f m) x q =
    ∑ i : Fin 3 × α, grouped f c (link π b) m i.1 i.2 * exp (-midRate f m o i*x) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => ?_
  simp only [blockMoment, internal_expand hm, grouped, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun h _ => ?_
  change exp (-(f (m (mate o q))*x)) * _ = _
  simp only [midRate, add_mul, neg_mul, neg_add, exp_add]
  ring

/-- The only exchange used in the outgroup equations is across an internal
edge with positive transition probability. Paper `lem:group`. -/
theorem block_detect (hm : ∀ i, Repeated.Mode Q (f i) (b i))
    (hf : ∀ i, 0 ≤ f i)
    (hminor : ∀ x, 0 < x → ∀ i j, f i = f j → ∀ u w, joint π Q x u w ≠ 0 →
      b i u * b j w = b j u * b i w)
    (hv : ∀ i, 0 < v i) (hr : 0 < r)
    (hsep : Function.Injective (fun d : Modes (Set.range f) => slope Subtype.val d v))
    (W : Pattern α → ℝ) (hrg : Regular f (grouped f (coefficients b W) (link π b)) r)
    (hz : ∀ o τ T, 0 < τ → 0 < T → average (patternMean π Q W) o v r τ T = 0) :
    ∀ q s x, 0 < x → patternMean π Q W q s x = 0 := by
  intro q s x hx
  let c := coefficients b W
  have he (d : Modes (Set.range f)) :
      blockMoment f (joint π Q) b c d x q = 0 := by
    refine block_resolve hx (hminor x hx) c d (fun o => ?_) q
    by_cases ht : Nonempty (Fiber f d)
    · obtain ⟨m, rfl⟩ := ht.some
      rw [block_expand hm]
      refine grouped_extract c (link π b) m o hf hr hrg ?_ x
      intro T hT
      exact group_zero c (link π b) o T hsep (fun τ hτ =>
        (average_expansion hm hf π W o hv hr hτ hT).symm.trans (hz o τ T hτ hT)) _
    · have := not_nonempty_iff.mp ht
      simp [blockMoment]
  rw [spectral_expansion hm, treeMean, ← Fintype.sum_fiberwise (labels f)]
  refine sum_eq_zero fun d _ => ?_
  have hp (n : Fiber f d) : pendant f n.val s = pendant Subtype.val d s := by
    simp only [pendant, fiber_value n]
  simp_rw [hp]
  rw [← sum_mul]
  exact mul_eq_zero_of_left (he d) _

end CasterGTR.History
