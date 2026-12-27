module
public import CompleteMDC.Signal
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

theorem cardinality (n m : ℝ) (hn : 1024 ≤ n) (half : m = n/2) :
    n^6 ≤ 2*(n-1)^2*m*m*(m-1)*(m-2)*(m-3)*(m-4)*(m-5) := by
  have p : 0 < n := by linarith
  calc
    _ ≤ 2*(n/2)^2*(n/4)^6 := by
      have h : 8192 ≤ n^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ n^6 by positivity)]
    _ = 2*(n/2)^2*(n/4)*(n/4)*(n/4)*(n/4)*(n/4)*(n/4) := by ring
    _ = 2*(n/2)^2*1*(n/4)*(n/4)*(n/4)*(n/4)*(n/4)*(n/4) := by ring
    _ ≤ _ := by
      have b : 0 < m-5 := by linarith
      have s : 0 < m-4 := by linarith
      have t : 0 < m-3 := by linarith
      have u : 0 < m-2 := by linarith
      have v : 0 < m-1 := by linarith
      have w : 0 < m := by linarith
      gcongr <;> linarith

theorem dominate (n W m h K : ℝ) (hn : 1024 ≤ n) (hW : n^6 ≤ W)
    (hm : 0 ≤ m) (simple : m ≤ n^2) (hh : h+1 ≤ 2*n)
    (rangeK : K ≤ 2*h*m) :
    m*(2*n*(h+1) - 2*(2*n-1) - (h+1)) + K/2 < W*margin n := by
  have pn : 0 < n := by linarith
  have a : 2*n*(h+1) - 2*(2*n-1) - (h+1) + h ≤ 4*n^2 := by nlinarith
  have b : 4*n^4 < W*margin n := by
    unfold margin
    field_simp
    have q : 0 < n^5 := by positivity
    nlinarith only [hW,q,mul_le_mul_of_nonneg_right hn q.le]
  linarith only [b,rangeK,mul_le_mul_of_nonneg_left a hm,
    mul_le_mul_of_nonneg_right simple (show 0 ≤ 4*n^2 by positivity)]

variable {A : Type} [DecidableEq A]

theorem decideProfile {I : Type} [Fintype I] [Nonempty I]
    (g : I → Tree A) (s : Tree A) (p : Tree A → ℕ)
    (n extraCost offset : ℝ) (d K : ℕ) (hn : 1024 ≤ n)
    (total : (size s : ℝ) = 2*n)
    (all : ∀ i, complete (g i) s) (data : validData n p (average g) s)
    (pos : 0 ≤ extraCost)
    (signalCost : disciplined p s → extraCost = offset + d)
    (sep : offset + ((K/2 : ℕ):ℝ) < Fintype.card I * margin n) :
    (∑ i, (score (g i) s : ℝ)) + extraCost ≤
      Fintype.card I * ideal n (2*n) + offset + ((K/2 : ℕ):ℝ) ↔
      disciplined p s ∧ 2*d ≤ K := by
  rw [profile g s all,← total]
  by_cases ok : disciplined p s
  · rw [optimal n hn p (average g) s data ok,signalCost ok]
    have u : (d:ℝ) ≤ ((K/2 : ℕ):ℝ) ↔ 2*d ≤ K := by
      rw [Nat.cast_le]
      omega
    rw [← u]
    exact ⟨fun v => ⟨ok,by linarith⟩,fun v => by linarith [v.2]⟩
  have wrong := (rigidity n hn p (average g) s total.le data).resolve_left
    (fun h => ok h.1)
  have t := mul_le_mul_of_nonneg_left wrong (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  exact iff_of_false (by linarith) (fun h => ok h.1)

end CompleteMDC
