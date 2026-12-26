module
public import CompleteMDC.Multi
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

variable {A : Type}

theorem ceiling (s : Tree A) : levels s + size s ≤ size s * size s := by
  induction s with
  | leaf => simp [levels,size]
  | fork l r il ir =>
    rw [levels,size]
    have a := leaves l
    have b := leaves r
    nlinarith [Nat.mul_le_mul_left (size r) a,Nat.mul_le_mul_right (size l) b]

variable [DecidableEq A]

theorem residual (g s : Tree A) (h : complete g s) : score g s < 2*size s^2 := by
  have a := pathLengths g s h
  have e := ceiling s
  have x := leaves s
  rw [sq]
  omega

theorem budget (n m h Q M P L c b d K : ℕ)
    (q : Q = 2*n^2+1) (u : M = Q*m*n+Q)
    (res : b < Q) (identity : c + Q*L = b + M*P)
    (lo : n*h ≤ P) (hi : L ≤ m*n)
    (shape : P = n*h → L + d = m*h) (rangeK : K ≤ 2*(m*h)) :
    c + Q*(m*h) ≤ M*(n*h) + Q*(K/2) + 2*n^2 ↔ P = n*h ∧ 2*d ≤ K := by
  have k : K/2 ≤ m*h := by omega
  have pos : 0 < Q := by omega
  rcases eq_or_lt_of_le lo with eq|lt
  · have e := shape eq.symm
    rw [← e,mul_add,← add_assoc,identity,← eq]
    constructor
    · intro t
      refine ⟨rfl,?_⟩
      by_contra! bad
      have v := Nat.mul_le_mul_left Q (show K/2+1 ≤ d by omega)
      rw [mul_add,mul_one] at v
      omega
    rintro ⟨_,ok⟩
    have v := Nat.mul_le_mul_left Q (show d ≤ K/2 by omega)
    omega
  have a := Nat.mul_le_mul_left M (show n*h+1 ≤ P by omega)
  have l := Nat.mul_le_mul_left Q hi
  have v := Nat.mul_le_mul_left Q k
  rw [mul_add,mul_one] at a
  rw [← mul_assoc] at l
  exact iff_of_false (by omega) (by omega)

theorem graphScore {E : Type} [Fintype E] (s : Tree A) (g : E → Tree A)
    (P : E → Finset A) (h : ℕ) (D : E → ℕ)
    (costs : ∀ e, score (g e) s + depth s (P e) + 2*(size s-1) = levels s)
    (arrange : ∀ e, depth s (P e) + D e = h+1) :
    (∑ e, (score (g e) s : ℝ)) =
      Fintype.card E * ((levels s : ℝ)-2*((size s:ℝ)-1)-(h+1)) +
      ((∑ e, D e : ℕ):ℝ) := by
  have u (e : E) : (score (g e) s : ℝ) =
      (levels s : ℝ)-2*((size s:ℝ)-1)-(h+1)+D e := by
    have a := congrArg (Nat.cast (R := ℝ)) (costs e)
    have b := congrArg (Nat.cast (R := ℝ)) (arrange e)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (leaves s)] at a
    push_cast at a b
    linarith
  simp only [u,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_sum]

end CompleteMDC
