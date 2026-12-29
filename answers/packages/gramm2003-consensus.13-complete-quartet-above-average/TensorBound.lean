module
public import TensorMoments
public import Mathlib.Data.Nat.Choose.Central

@[expose] public noncomputable section
namespace CompleteQuartets
open Finset

theorem alpha_nonneg (h : ℕ) : 0≤alpha h := by unfold alpha; positivity

/-- Tensor weights, with the first coordinate outside all later coordinates. -/
def Tensor (h : ℕ) : ℕ→Type
  | 0 => ℝ
  | k+1 => Fin h → Tensor h k

def Vectors (h : ℕ) : ℕ→Type
  | 0 => Unit
  | k+1 => Signs h × Vectors h k

def value (h : ℕ) : (k : ℕ) → Tensor h k → Vectors h k → ℝ
  | 0, w, _ => w
  | k+1, w, (s,t) => linear (fun i=>value h k (w i) t) s

def totalAbs (h : ℕ) : (k : ℕ) → Tensor h k → ℝ
  | 0, w => |w|
  | k+1, w => ∑i,totalAbs h k (w i)

def average (h : ℕ) : (k : ℕ) → (Vectors h k → ℝ) → ℝ
  | 0,f => f ()
  | k+1,f => average h k (fun t=>mean fun s=>f (s,t))

theorem average_mono {h k : ℕ} {f g : Vectors h k→ℝ} (hw : ∀t,f t≤g t) :
    average h k f≤average h k g := by
  induction k with
  | zero => exact hw ()
  | succ k ih => exact ih (fun t=>mean_mono fun s=>hw (s,t))

theorem average_sum {I : Type*} [Fintype I] (h k : ℕ) (f : Vectors h k→I→ℝ) :
    average h k (fun t=>∑i,f t i)=∑i,average h k (fun t=>f t i) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [average,mean_sum]; exact ih _

theorem average_mul (h k : ℕ) (a : ℝ) (f : Vectors h k→ℝ) :
    average h k (fun t=>a*f t)=a*average h k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [average,mean_mul]; exact ih _

/-- For d disjoint sign groups the absolute mean of a multilinear tensor is
at least alpha_h^d times its coefficient 1-norm. -/
theorem tensor_bound (h k : ℕ) (w : Tensor h k) :
    (alpha h)^k * totalAbs h k w ≤ average h k (fun s=>|value h k w s|) := by
  induction k with
  | zero => simp [totalAbs,value,average]
  | succ k ih =>
    calc
      _ = alpha h * ∑ i,(alpha h)^k*totalAbs h k (w i) := by
        simp only [totalAbs,←mul_sum,pow_succ]; ring
      _ ≤ alpha h * ∑ i, average h k (fun t=>|value h k (w i) t|) :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun i _=>ih (w i))) (alpha_nonneg _)
      _ = average h k (fun t=>alpha h*∑i,|value h k (w i) t|) := by
        rw [average_mul,average_sum]
      _ ≤ _ := average_mono (fun t=>majority_bound (fun i=>value h k (w i) t))

private def centralRate (m : ℕ) : ℝ := (m.centralBinom : ℝ)/4^m

private theorem central_rec (m : ℕ) : (2*(m+1 : ℝ))*centralRate (m+1) =
    (2*m+1)*centralRate m := by
  have h : ((m:ℝ)+1)*((m+1).centralBinom:ℝ)=2*(2*(m:ℝ)+1)*(m.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  unfold centralRate
  rw [pow_succ]
  field_simp
  nlinarith

private theorem central_lower (m : ℕ) (hm : 0<m) : 1≤4*m*(centralRate m)^2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases z : m=0
    · subst m; norm_num [centralRate,Nat.centralBinom]
    · have old := ih (by omega)
      have eq := congrArg (fun x : ℝ=>x^2) (central_rec m)
      have mp : 0<(m:ℝ)+1 := by positivity
      have sq := sq_nonneg (centralRate m)
      push_cast at *
      have target : (m+1:ℝ) * (4*(m+1 : ℝ)*centralRate (m+1)^2) =
          (m+1:ℝ)*(4*m*centralRate m^2)+centralRate m^2 := by nlinarith only [eq]
      apply le_of_mul_le_mul_left (a:=(m:ℝ)+1) _ mp
      nlinarith only [target,mul_le_mul_of_nonneg_left old mp.le,sq]

private theorem even_rate (m : ℕ) (hm : 0<m) : alpha (2*m)=centralRate m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have a : 2*(k+1)-1=2*k+1 := by omega
  have b : (2*k+1)/2=k := by omega
  have eq : (2*(k+1)).choose (k+1)=2*((2*k+1).choose k) := by
    have s := Nat.choose_succ_succ (2*k+1) k
    have c := Nat.choose_symm (show k≤2*k+1 by omega)
    rw [show 2*k+1-k=k+1 by omega] at c
    rw [show 2*(k+1)=2*k+1+1 by omega,s,c]; omega
  unfold alpha centralRate
  rw [a,b,Nat.centralBinom_eq_two_mul_choose,eq]
  push_cast
  rw [pow_succ,pow_mul,pow_succ]
  norm_num
  ring

private theorem odd_rate (m : ℕ) : alpha (2*m+1)=centralRate m := by
  unfold alpha centralRate
  rw [Nat.add_sub_cancel,show 2*m/2=m by omega,Nat.centralBinom_eq_two_mul_choose,pow_mul]
  norm_num

/-- An elementary binomial estimate, including the exact small-order endpoint. -/
theorem alpha_square (h : ℕ) (hh : 0<h) : 1≤2*h*(alpha h)^2 := by
  rcases Nat.even_or_odd h with ⟨k,eq⟩|⟨k,eq⟩
  · rw [show h=2*k by omega,even_rate k (by omega)]
    push_cast
    nlinarith only [central_lower k (by omega)]
  · rw [show h=2*k+1 by omega,odd_rate]
    by_cases z : k=0
    · subst k; norm_num [centralRate,Nat.centralBinom]
    · push_cast
      nlinarith only [central_lower k (by omega),sq_nonneg (centralRate k)]

end CompleteQuartets
