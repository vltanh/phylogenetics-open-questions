module

public import FocalFusion.Defs

set_option autoImplicit false

@[expose] public section

namespace FocalFusion

open scoped BigOperators

noncomputable section

theorem adjacentMarginalPropagation {K : Type*} [Fintype K]
    (μ ν : K → ℝ) (γ τ : K → K → ℝ)
    (hColumn : ∀ b, ν b = ∑ a, γ a b)
    (hKernel : ∀ a b, μ a * τ a b = γ a b) :
    ∀ b, (∑ a, μ a * τ a b) = ν b := by
  intro b
  rw [hColumn b]
  exact Finset.sum_congr rfl (fun a _ => hKernel a b)

theorem priorCorrection {I X : Type*} [Fintype I] [Nonempty I]
    (prior : X → ℝ) (likelihood posterior : I → X → ℝ) (norm : I → ℝ) (x : X)
    (hPrior : 0 < prior x) (_hNorm : ∀ i, 0 < norm i)
    (hBayes : ∀ i, norm i * posterior i x = prior x * likelihood i x) :
    (∏ i, norm i) * ((∏ i, posterior i x) / prior x ^ (Fintype.card I - 1)) =
      prior x * (∏ i, likelihood i x) := by
  have hcard : 0 < Fintype.card I := Fintype.card_pos
  have hsplit : Fintype.card I = Fintype.card I - 1 + 1 := by omega
  have hprod : (∏ i, norm i) * (∏ i, posterior i x) =
      prior x ^ Fintype.card I * (∏ i, likelihood i x) := by
    rw [← Finset.prod_mul_distrib]
    calc
      _ = ∏ i, prior x * likelihood i x := Finset.prod_congr rfl (fun i _ => hBayes i)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  calc
    _ = ((∏ i, norm i) * (∏ i, posterior i x)) / prior x ^ (Fintype.card I - 1) := by ring
    _ = _ := by
      have hpow : prior x ^ Fintype.card I = prior x ^ (Fintype.card I - 1) * prior x := by
        conv_lhs => rw [hsplit, pow_succ]
      rw [hprod, hpow]
      field_simp [ne_of_gt hPrior]

theorem spanCertificate {D : Type*} [Fintype D]
    (reachable : Set (D → ℝ)) (total next : D → ℝ) (τ : ℝ)
    (hNonneg : ∀ v ∈ reachable, 0 ≤ dot v total)
    (hZero : ∀ v ∈ reachable, dot v total = 0 → dot v next = 0) :
    (∀ v ∈ reachable, 0 < dot v total → dot v next / dot v total = τ) ↔
      ∀ v ∈ Submodule.span ℝ reachable, dot v (next - τ • total) = 0 := by
  have hlinear (v : D → ℝ) : dot v (next - τ • total) = dot v next - τ * dot v total := by
    unfold dot
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro heq v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
        rw [hlinear]
        have ht := hNonneg w hw
        rcases ht.eq_or_lt with h | h
        · rw [hZero w hw h.symm, ← h, mul_zero, sub_zero]
        · have hh := (div_eq_iff (ne_of_gt h)).mp (heq w hw h)
          rw [hh, sub_self]
    | zero => simp [dot]
    | add v w _ _ iv iw =>
        simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib] at iv iw ⊢
        rw [iv, iw, add_zero]
    | smul c v _ ih =>
        unfold dot at ih ⊢
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [← Finset.mul_sum, ih, mul_zero]
  · intro heq v hv ht
    have hh := heq v (Submodule.subset_span hv)
    rw [hlinear] at hh
    apply (div_eq_iff (ne_of_gt ht)).mpr
    exact sub_eq_zero.mp hh

theorem independentTensorTransition {I J : Type*} [Fintype I] [Fintype J]
    (left : I → ℝ) (right : J → ℝ) (a : I → ℝ) (b : J → ℝ) :
    (∑ ij : I × J, (left ij.1 * right ij.2) * (a ij.1 * b ij.2)) =
      (∑ i, left i * a i) * (∑ j, right j * b j) := by
  classical
  calc
    _ = ∑ i, ∑ j, (left i * a i) * (right j * b j) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]

theorem expectedRewardByMarginals {T W K : Type*} [Fintype T] [Fintype W] [DecidableEq K]
    (law : W → ℝ) (evaluate : T → W → K) (prediction : T → K) :
    (∑ w, law w * (∑ i, if evaluate i w = prediction i then (1 : ℝ) else 0)) =
      ∑ i, ∑ w, if evaluate i w = prediction i then law w else 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro w _
  split <;> simp_all

theorem completionMassUpperBound {W : Type*}
    (mass : W → ℝ) (completions : Finset W) (word : W)
    (hNonnegative : ∀ w ∈ completions, 0 ≤ mass w) (hWord : word ∈ completions) :
    mass word ≤ completions.sum mass := by
  exact Finset.single_le_sum (fun w hw => hNonnegative w hw) hWord

private def word (a b c : Bool) : Word := ![a,b,c]

private theorem all_words : (Finset.univ : Finset Word) =
    {word false false false, word false false true, word false true false, word false true true,
      word true false false, word true false true, word true true false, word true true true} := by
  decide +kernel

private theorem sum_words (f : Word → ℝ) :
    (∑ z, f z) =
      f (word false false false) + f (word false false true) +
      f (word false true false) + f (word false true true) +
      f (word true false false) + f (word true false true) +
      f (word true true false) + f (word true true true) := by
  rw [all_words]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  ring

theorem identicalParityAdjacencies (s : ℝ) (i : Fin 2) (a b : Bool) :
    edgeMarginal (firstLaw s) i a b = 1 / 4 := by
  fin_cases i <;> cases a <;> cases b <;>
    norm_num [edgeMarginal, sum_words, firstLaw, parity, Fin.prod_univ_three, word] <;> ring

theorem positive_focal_laws :
    (∑ z, firstLaw 1 z) = 1 ∧ (∑ z, firstLaw (-1) z) = 1 ∧
    (∑ z, secondLaw z) = 1 ∧
    (∑ z, fusedLaw 1 z) = 1 ∧ (∑ z, fusedLaw (-1) z) = 1 ∧
    ∀ z, 0 < firstLaw 1 z ∧ 0 < firstLaw (-1) z ∧ 0 < secondLaw z ∧
      0 < fusedLaw 1 z ∧ 0 < fusedLaw (-1) z := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · norm_num [sum_words, firstLaw, parity, Fin.prod_univ_three, word]
  · norm_num [sum_words, firstLaw, parity, Fin.prod_univ_three, word]
  · norm_num [sum_words, secondLaw, word]
  · norm_num [sum_words, fusedLaw, firstLaw, secondLaw, parity, Fin.prod_univ_three, word]
  · norm_num [sum_words, fusedLaw, firstLaw, secondLaw, parity, Fin.prod_univ_three, word]
  · intro z
    have hz : z ∈ (Finset.univ : Finset Word) := Finset.mem_univ _
    rw [all_words] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h|h|h|h|h|h|h|h <;> subst z <;>
      norm_num [fusedLaw, firstLaw, secondLaw, parity, Fin.prod_univ_three, word]

theorem differingFusedNodeMarginals :
    nodeMarginal (fusedLaw 1) 0 true = 19 / 50 ∧
      nodeMarginal (fusedLaw (-1)) 0 true = 31 / 50 := by
  constructor <;>
    norm_num [nodeMarginal, sum_words, fusedLaw, firstLaw, secondLaw, parity, Fin.prod_univ_three, word]

set_option maxHeartbeats 2500000 in
theorem distinctParityDecisions :
    UniqueBest (fusedLaw 1) plusWord ∧ UniqueBest (fusedLaw (-1)) minusWord ∧
    UniqueBest (nodeUtility (fusedLaw 1)) plusWord ∧
    UniqueBest (nodeUtility (fusedLaw (-1))) minusWord ∧
    UniqueBest (edgeUtility (fusedLaw 1)) plusWord ∧
    UniqueBest (edgeUtility (fusedLaw (-1))) minusWord := by
  have hplus : plusWord = word false true true := by decide +kernel
  have hminus : minusWord = word true true true := by decide +kernel
  rw [hplus, hminus]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro z hz <;>
    have hzmem : z ∈ (Finset.univ : Finset Word) := Finset.mem_univ _ <;>
    rw [all_words] at hzmem <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem <;>
    rcases hzmem with h|h|h|h|h|h|h|h <;> subst z <;> (try contradiction)
  all_goals norm_num [nodeUtility, edgeUtility, nodeMarginal, edgeMarginal, sum_words, fusedLaw,
      firstLaw, secondLaw, parity, Fin.prod_univ_three, Fin.sum_univ_succ, word]

end

end FocalFusion
