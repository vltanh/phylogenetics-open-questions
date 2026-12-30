module
public import BlockInformation.Finite

@[expose] public section
namespace BlockInformationProof
open scoped BigOperators
open BlockInformation Filter

lemma plus_mix (q : ℚ) (x : Pattern) :
    plusPattern q x = (1-q) * plusPattern 0 x + q * plusPattern 1 x := by
  have h (i j : Nucleotide) : jc q i j = (1-q)*jc 0 i j + q*jc 1 i j := by
    unfold jc
    ring
  unfold plusPattern
  simp only [h, mul_add,add_mul, Finset.sum_add_distrib, ← mul_div_assoc, ← add_div]
  congr 1
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

lemma mix {p p₀ p₁ : Pattern → ℚ} (q : ℚ) (m : ℚ) (h : ∀ x, p x = (1-q)*p₀ x + q*p₁ x)
    (h₀ : facts p₀ m) (h₁ : facts p₁ 0) : facts p ((1-q)*m) := by
  obtain ⟨h0,l0,r0,a0⟩ := h₀
  obtain ⟨h1,l1,r1,a1⟩ := h₁
  have linear (f) : av p f = (1-q)*av p₀ f + q*av p₁ f := by
    simp [av,h,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  refine ⟨?_,fun i => ?_,fun i => ?_,?_⟩
  · simp only [h,Finset.sum_add_distrib,← Finset.mul_sum,h0,h1]; ring
  · simp [linear,l0,l1]
  · simp [linear,r0,r1]
  · simp [linear,a0,a1]

def statistic {b : ℕ} (x : Fin b → Pattern) : ℚ := ∑ i, tot (left i) x * tot (right i) x

lemma expand_score (b : ℕ) (x : Fin b → Pattern) :
    blockScore b (blockCounts x) = 16 / (9 * b : ℚ) * statistic x := by
  unfold statistic blockScore dot
  congr 1
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [tot,left,right,blockCounts, Finset.sum_sub_distrib]
  ring

lemma mean {p : Pattern → ℚ} {m : ℚ} (h : facts p m) (b : ℕ) (hb : 0 < b) :
    blockMean b p = (16/9) * m := by
  obtain ⟨hp,hl,hr,hm⟩ := h
  change av (law p b) (fun x => blockScore b (blockCounts x)) = _
  simp only [expand_score,statistic,av_left,av_sum, pair hp (hl _) (hr _),← Finset.mul_sum]
  rw [← hm]
  unfold raw
  rw [av_sum]
  have nb : (b : ℚ) ≠ 0 := by positivity
  field_simp

lemma square {b : ℕ} (x : Fin b → Pattern) :
    statistic x ^ 2 =
    ∑ i, ∑ j, tot (left i) x * tot (right i) x * tot (left j) x * tot (right j) x := by
  simp only [statistic,sq,Finset.sum_mul_sum,mul_assoc]

lemma second_score {p : Pattern → ℚ} {m : ℚ} (h : facts p m) (b : ℕ) :
    blockSecondMoment b p = (16/(9*b : ℚ))^2 *
      (b * av p (fun x => raw x ^ 2) + (b : ℚ) * (b - 1 : ℚ) * paired p) := by
  obtain ⟨hp,hl,hr,_⟩ := h
  change av (law p b) (fun x => blockScore b (blockCounts x) ^ 2) = _
  have rsq (x : Pattern) :
      raw x ^ 2 = ∑ i, ∑ j, left i x * right i x * left j x * right j x := by
    simp only [raw,sq,Finset.sum_mul_sum,mul_assoc]
  simp only [expand_score,mul_pow,square,av_left,av_sum,
    fourth hp (hl _) (hr _) (hl _) (hr _), rsq,paired,Finset.sum_add_distrib,← Finset.mul_sum]

end BlockInformationProof
