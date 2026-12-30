module

public import SixTaxonRoot.Range
public import SixTaxonRoot.BoundedSample

@[expose] public section

noncomputable section
namespace SixTaxonRoot
open Finset

variable {A : Type} [Fintype A]

lemma expected_count (p : A → ℝ) (S : A → Finset ℕ) (U : Finset ℕ) :
    avg p (fun a => (#(U ∩ S a) : ℝ)) =
      ∑ u ∈ U, avg p (fun a => presence (S a) u) := by
  have point (a : A) : (#(U ∩ S a) : ℝ) = ∑ u ∈ U, presence (S a) u := by
    simp [presence]
  simp_rw [point]
  unfold avg
  simp only [mul_sum]
  exact sum_comm

theorem pooled_mean {A : Type} [Fintype A] (p : A → ℝ) (S : A → Finset ℕ)
    (d : SplitData) (hm : Marginals p S d) (i : Fin 3) :
    avg p (fun a => pooledScore (S a) i) = dataScore d i := by
  obtain ⟨h1,h2,h3⟩ := hm i
  have facts : ∀ j, pairMask j ∉ triples j ∧ #(triples j) = 2 ∧ #(acrossPairs j) = 4 := by
    decide
  obtain ⟨h0,ht,ha⟩ := facts i
  have t : (∑ u ∈ triples i, avg p (fun a => presence (S a) u)) = 2 * d.triple i := by
    rw [sum_congr rfl h2, sum_const, ht]
    simp [two_mul]
  have r : (∑ u ∈ acrossPairs i, avg p (fun a => presence (S a) u)) = 4 * d.across i := by
    rw [sum_congr rfl h3, sum_const, ha]
    norm_num
  unfold pooledScore losses dataScore
  rw [avg_sub, avg_mul, expected_count, expected_count, sum_insert h0, h1, t, r]
  ring

end SixTaxonRoot
