module

public import NetworkNodalBounds.RailMotion

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Family
variable {n : ℕ} {p q : Fin n ≃ Fin n} {i j : Fin n}


def pay (p q : Fin n ≃ Fin n) (i j : Fin n) :=
  (if (q i).val = n-1 then lows p q j else 0) +
  (if (q j).val = 1 then highs p q i else 0)

theorem pay_total (hn : 3 ≤ n) (p q : Fin n ≃ Fin n) :
    ∑ i, ∑ j, pay p q i j = (∑ i, lows p q i) + (∑ i, highs p q i) := by
  unfold pay
  simp only [sum_add_distrib,single q (a:=1) (by omega)]
  rw [sum_comm]
  simp only [single q (a:=n-1) (by omega)]

theorem column_eq (hn : 3 ≤ n) (hp : FixesFirst p) (hq : FixesFirst q) :
    column p q = 2 * ∑ i, ∑ j, pay p q i j := by
  have h (i : Fin n) : gap (marks p i) (marks q i) + marks p i =
      2*(lows p q i + highs p q i) + marks q i := by
    have := zero_iff hp i
    have := zero_iff hq i
    unfold gap marks lows highs small large mark
    split_ifs <;> omega
  have hm (e : Fin n ≃ Fin n) : ∑ i, marks e i = ∑ i ∈ range n, mark n i :=
    total_rows (mark n) e
  have he := sum_congr (s₁:=univ) rfl (fun i _ => h i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,hm p,hm q] at he
  rw [column,pay_total hn]
  exact Nat.add_right_cancel he

theorem positive (p : Fin n ≃ Fin n) (hj : 0 < (p j).val) (lt : (p j).val < (p i).val) :
    0 < weights p i j := by
  unfold weights
  simp [core,hj.ne']
  split_ifs <;> omega

theorem pay_le (hn : 3 ≤ n) (hp : FixesFirst p) (hq : FixesFirst q) (i j : Fin n) :
    gap (weights p i j) (weights q i j) + 2*pay p q i j ≤
      weights p i j + weights q i j := by
  have h₁ := zero_iff hp i
  have h₂ := zero_iff hp j
  have h₃ := zero_iff hq i
  have h₄ := zero_iff hq j
  have h₅ := inj p i j
  have h₆ := inj q i j
  have aux : pay p q i j = 0 ∨
      (pay p q i j = 1 ∧ 0 < (p j).val ∧ (p j).val < (p i).val ∧
        0 < (q j).val ∧ (q j).val < (q i).val) := by
    unfold pay lows highs small large
    split_ifs <;> omega
  unfold gap
  rcases aux with h|⟨e,a,b,c,d⟩
  · omega
  have := positive p a b
  have := positive q c d
  omega

theorem inside_bound (hn : 3 ≤ n) (hp : FixesFirst p) (hq : FixesFirst q) :
    inside p q + column p q ≤ 2*mass n := by
  have he := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
    (fun j _ => pay_le hn hp hq i j))
  simp only [sum_add_distrib,← mul_sum,mass_eq n hn] at he
  rw [inside,column_eq hn hp hq,two_mul (mass n)]
  exact he


end Family

end NetworkNodalBoundsChallenge
