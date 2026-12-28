module

public import OrderedDisplays.Transfer
public import OrderedDisplays.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Chain

variable {H K : Type} [Fintype H] [Fintype K] {P : Chain H} {Q : Chain K}

lemma split_product (f : H → ℝ) (g : K → ℝ) :
    (∑ u : H × K, f u.1 * g u.2) = (∑ i, f i)*(∑ j, g j) := by
  simp only [Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

lemma Stationary.prod (hp : P.Stationary) (hq : Q.Stationary) :
    (P.prod Q).Stationary := by
  classical
  constructor
  · intro i
    exact mul_pos (hp.prior_pos _) (hq.prior_pos _)
  · change ∑ u : H × K, P.prior u.1 * Q.prior u.2 = 1
    rw [split_product,hp.total,hq.total,mul_one]
  · rintro ⟨i,j⟩ ⟨u,v⟩
    simp [Chain.prod,hp.init,hq.init,Prod.mk.injEq]
    split_ifs <;> simp_all
  · intro k i j
    simp only [Chain.prod]
    rw [hp.next k,hq.next k,← split_product]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  · intro i j
    exact mul_nonneg (hp.nonneg _ _) (hq.nonneg _ _)
  · intro k i
    exact (split_product (P.jump k i.1) (Q.jump k i.2)).trans
      (by rw [hp.row,hq.row,mul_one])
  · intro k i
    simp only [Chain.prod]
    have eq := split_product (fun u => P.prior u * P.jump k u i.1)
      (fun v => Q.prior v * Q.jump k v i.2)
    rw [hp.invariant,hq.invariant] at eq
    rw [← eq]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring

lemma advance_prod (P : Chain H) (Q : Chain K) (f : H × K → ℝ) (i : H) (j : K) :
    (P.prod Q).advance 1 f (i,j) =
      P.advance 1 (fun u => Q.advance 1 (fun v => f (u,v)) j) i := by
  simp only [advance,Chain.prod,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

lemma invertible.prod (hp : P.invertible) (hq : Q.invertible) :
    (P.prod Q).invertible := by
  intro f g h
  have eq (j : K) :
      (fun u => Q.advance 1 (fun v => f (u,v)) j) =
      (fun u => Q.advance 1 (fun v => g (u,v)) j) := by
    apply hp
    funext i
    rw [← advance_prod P Q f,← advance_prod P Q g,h]
  funext z
  have eq' : (fun v => f (z.1,v)) = (fun v => g (z.1,v)) :=
    hq (funext fun j => congrFun (eq j) z.1)
  exact congrFun eq' z.2

lemma one_pair (hp : P.Stationary) (k : ℕ) (f : H → ℝ) : P.pair k f 1 = P.mean f := by
  simp [pair,advance_one hp]

lemma pair_one (hp : P.Stationary) (k : ℕ) (f : H → ℝ) : P.pair k 1 f = P.mean f := by
  simp only [pair,mean,advance,Pi.one_apply,one_mul,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,hp.invariant]

lemma mean_one (hp : P.Stationary) : P.mean 1 = 1 := by simp [mean,hp.total]

lemma mean_prod (P : Chain H) (Q : Chain K) (u : H → ℝ) (v : K → ℝ) :
    (P.prod Q).mean (fun i => u i.1 * v i.2) = P.mean u * Q.mean v := by
  unfold mean
  rw [← split_product]
  simp only [Chain.prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma pair_prod (P : Chain H) (Q : Chain K) (k : ℕ)
    (f g : H → ℝ) (u v : K → ℝ) :
    (P.prod Q).pair k (fun i => f i.1 * u i.2) (fun i => g i.1 * v i.2) =
      P.pair k f g * Q.pair k u v := by
  unfold pair
  rw [← mean_prod]
  congr 1
  funext i
  unfold advance
  rw [Finset.mul_sum,Finset.mul_sum _ _ (f i.1), Finset.mul_sum _ _ (u i.2),← split_product]
  simp only [Chain.prod]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Stationary.nonempty (hp : P.Stationary) : Nonempty H := by
  by_contra h
  have ht := hp.total
  have : IsEmpty H := not_nonempty_iff.mp h
  simp at ht

end Chain

theorem binary_stationary {p r : ℝ} (h : Switch p r) : (binary p r).Stationary := by
  have hp := h.1
  have hq := h.flip.1
  have hr : r < 1 := lt_of_le_of_lt (le_abs_self r) h.2.2.2.1
  constructor
  · rintro (_|_)
    · exact hp
    · exact hq
  · simp [binary,leftMass]
  · rintro (_|_) (_|_) <;> simp [binary,leftMass]
  · rintro k (_|_) (_|_) <;> simp [binary,leftMass,pow_succ] <;> ring
  · rintro (_|_) (_|_) <;> simp only [binary,leftMass,pow_one,Bool.false_eq_true,
      Bool.true_eq_false,ite_false,ite_true]
    · simpa only [mul_comm] using h.2.2.2.2.1
    · linarith [mul_pos hq (sub_pos.mpr hr)]
    · linarith [mul_pos hp (sub_pos.mpr hr)]
    · linarith [h.2.2.2.2.2]
  · rintro k (_|_) <;> simp [binary,leftMass] <;> ring
  · rintro k (_|_) <;> simp [binary,leftMass] <;> ring

theorem binary_invertible {p r : ℝ} (hr : r ≠ 0) : (binary p r).invertible := by
  intro f g h
  have a := congrFun h false
  have b := congrFun h true
  simp [Chain.advance,binary,leftMass] at a b
  funext i
  apply mul_left_cancel₀ hr
  cases i
  · linear_combination ((1-p) + p*r) * a - ((1-p) * (1-r)) * b
  · linear_combination (-p*(1-r)) * a + (p + (1-p)*r) * b

theorem trivial_stationary : trivialChain.Stationary := by
  constructor <;> simp [trivialChain]

theorem trivial_invertible : trivialChain.invertible := by
  intro f g h
  exact funext fun i => by simpa [trivialChain,Chain.advance] using congrFun h i

end OrderedDisplays
