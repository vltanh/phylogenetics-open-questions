module
public import ShortTBR.Gates
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

variable {u P : ℝ} {c : Cut}

def mg (d : ℝ) := Real.exp (Real.log (2/3)*d)

theorem mg_point (a b : Both) :
    mg (change a b) ≤ 1-conflict a.2 b.2/3+conflict a.1 b.1/2 ∧
    mg (change a b) ≤ 1+(1-conflict a.2 b.2)/2 := by
  have x : Real.exp (Real.log (2/3)) = 2/3 := Real.exp_log (by norm_num)
  unfold change mg conflict
  split_ifs <;> norm_num [Real.exp_neg,x]

theorem mean_site (c : Cut) :
    E (scores c) id = (E (joint c false) after-E (joint c false) before)*(1-c.q) +
      (E (joint c true) after-E (joint c true) before)*c.q := by
  rw [E_scores]
  simp only [id,change,E_sub]
  rfl

theorem tilt_site (hu : 0 < u) (hp : P ≤ 1/2) (v : c.valid u P) :
    E (scores c) mg ≤
      (1-E (joint c false) after/3+E (joint c false) before/2)*(1-c.q) +
      (1+(1-E (joint c true) after)/2)*c.q := by
  have p := pos_joint hu hp v
  have a := (p false).mono (f := fun z => mg (change z.1 z.2))
    (g := fun z => 1-(1/3)*after z+(1/2)*before z)
    (fun z => by simpa only [div_eq_inv_mul,mul_one,after,before] using (mg_point z.1 z.2).1)
  have b := (p true).mono (f := fun z => mg (change z.1 z.2))
    (g := fun z => 1+(1/2)*(1-after z))
    (fun z => by simpa only [div_eq_inv_mul,mul_one,after] using (mg_point z.1 z.2).2)
  simp only [E_add,E_sub,E_mul,joint_const] at a b
  rw [E_scores]
  have q := v.2.1.trans hp
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    (mul_le_mul_of_nonneg_right (by linarith) (hu.le.trans v.1))

theorem rates (hu : 0 < u) (hp : P ≤ 1/96) (scale : 96*P^2 ≤ u) (v : c.valid u P) :
    c.parity/2 ≤ E (scores c) id ∧ E (scores c) mg ≤ 1-c.parity/8 := by
  obtain ⟨w,_⟩ := total_parity hu (by linarith) v
  have d := hu.trans_le w
  have q := hu.trans_le v.1
  have p := q.trans_le v.2.1
  have q' : 0 ≤ 1-c.q := by linarith [v.2.1]
  have a := new_cost hu hp v false
  have b := new_cost hu hp v true
  simp only [Bool.false_eq_true,↓reduceIte] at a b
  have t := true_cost hu hp v
  have o : E (joint c true) before ≤ 1 := by
    rw [← joint_const c true 1]
    apply (pos_joint hu (by linarith) v true).mono
    intro z
    unfold before conflict
    split <;> norm_num
  have qd := mul_le_mul_of_nonneg_right (v.2.1.trans hp) d.le
  have pd := mul_le_mul_of_nonneg_right hp d.le
  have pq := mul_le_mul_of_nonneg_right v.2.1 p.le
  have pq' := mul_nonneg (mul_nonneg p.le q.le) d.le
  have pq'' := mul_nonneg (sq_nonneg P) q.le
  have af := mul_le_mul_of_nonneg_right a q'
  have bt := mul_le_mul_of_nonneg_right b q.le
  have tf := mul_le_mul_of_nonneg_right t q'
  have ot := mul_le_mul_of_nonneg_right o q.le
  constructor
  · rw [mean_site]
    linarith only [w,scale,qd,pd,pq,pq',pq'',af,bt,tf,ot,d]
  apply (tilt_site hu (by linarith) v).trans
  linarith only [w,scale,qd,pd,pq,pq',pq'',af,bt,tf,d]

end ShortTBR
