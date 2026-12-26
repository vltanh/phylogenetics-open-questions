module
public import ShortTBR.Gain
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

def tilt (t d : ℝ) := Real.exp (t*d)

variable {u P : ℝ} {c : Cut}

theorem pos_scores (hu : 0 < u) (hp : P ≤ 1/2) (v : c.valid u P) :
    Positive (scores c) :=
  (pos_flip (hu.le.trans v.1) (v.2.1.trans hp) false).bind fun b =>
    (pos_joint hu hp v b).map fun z => change z.1 z.2

theorem pos_run {xs : Law ℝ} (p : Positive xs) (m : ℕ) :
    Positive (replicateLaw xs m) := by
  induction m with
  | zero => intro f h; simpa [replicateLaw,E] using h 0
  | succ m ih =>
    rw [replicateLaw]
    exact ih.bind fun n => p.map fun d => n+d

theorem product_tilt (xs : Law ℝ) (t : ℝ) (m : ℕ) :
    E (replicateLaw xs m) (tilt t) = (E xs (tilt t))^m := by
  induction m with
  | zero => simp [replicateLaw,E,tilt]
  | succ m ih =>
    have a (d : ℝ) :
        E (xs.map fun y => (d+y.1,y.2)) (tilt t) = tilt t d*E xs (tilt t) := by
      rw [E_map _ (fun x => d+x),← E_mul]
      simp [tilt,mul_add,Real.exp_add]
    rw [replicateLaw,E_bind]
    simp only [a,E_scale,ih,pow_succ]

theorem tilt_bound {t b : ℝ} (ht : t ≤ 0) (v : Positive (scores c))
    (bound : E (scores c) (tilt t) ≤ 1-b) (m : ℕ) :
    risk c m ≤ Real.exp (-(m : ℝ)*b) := by
  have p := v (tilt t) fun _ => (Real.exp_pos _).le
  apply le_trans ((pos_run v m).mono (g := tilt t) ?_)
  · rw [product_tilt,show -(m : ℝ)*b = (m:ℝ)*(-b) by ring,Real.exp_natCast_mul]
    exact pow_le_pow_left₀ p (by linarith [Real.add_one_le_exp (-b)]) m
  intro x
  split
  · exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos ht (by assumption))
  exact (Real.exp_pos _).le

theorem short_edges (c : Cut) (u P : ℝ)
    (hu : 0 < u) (scale : 96*P^2 ≤ u) (v : c.valid u P) (m : ℕ) :
    c.parity/2 ≤ E (scores c) id ∧ u/2 ≤ E (scores c) id ∧
    risk c m ≤ Real.exp (-(m : ℝ)*(c.parity/8)) ∧
    risk c m ≤ Real.exp (-(m : ℝ)*(u/8)) := by
  have hp := v.1.trans v.2.1
  have p : P ≤ 1/96 := by nlinarith
  have h : P ≤ 1/2 := by linarith
  have e := (total_parity hu h v).1
  obtain ⟨g,t⟩ := rates hu p scale v
  have l : Real.log (2/3) ≤ 0 := (Real.log_neg (by norm_num) (by norm_num)).le
  exact ⟨g,by linarith,tilt_bound l (pos_scores hu h v) t m,
    tilt_bound l (pos_scores hu h v) (t.trans (by linarith)) m⟩

end ShortTBR
